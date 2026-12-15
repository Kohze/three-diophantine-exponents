"""Rebuild from source in an empty directory and audit public theorems."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("--mathlib", type=Path, help="Prebuilt checkout of the pinned mathlib")
parser.add_argument("--jobs", type=int, default=3)
parser.add_argument("--fresh", action="store_true", help="Replay the entire dependency closure")
parser.add_argument("--compile-only", action="store_true", help="Stop after axiom inspection")
args = parser.parse_args()
if args.jobs < 1:
    parser.error("jobs must be positive")
lib = args.mathlib.resolve() if args.mathlib else root / ".lake/packages/mathlib"
rev = "d13f23b723b8a846827a245b89c10fc7d3f11612"
def get(cwd, *cmd):
    return subprocess.check_output(cmd,cwd=cwd,encoding="utf-8").strip()

if not lib.is_dir() or get(lib,"git","rev-parse","HEAD") != rev:
    raise SystemExit("Install mathlib at the revision pinned in lakefile.toml.")
if get(lib,"git","status","--porcelain","--untracked-files=no"):
    raise SystemExit("Tracked changes in the mathlib checkout.")
lean = Path(get(root,"elan","which","lean"))
version = get(root,lean,"--version")
if "version 4.34.1," not in version:
    raise SystemExit(version)
print(version,flush=True)
print("Mathlib",rev,flush=True)
checker = lean.with_name("leanchecker"+lean.suffix)
base = lib if args.mathlib else root
paths = [lib/".lake/build/lib/lean",*sorted((base/".lake/packages").glob("*/.lake/build/lib/lean"))]
if not (paths[0]/"Mathlib/Basic/Real/Basic.olean").exists():
    raise SystemExit("Run lake exe cache get in the project or use --mathlib with a prebuilt checkout.")
sources = {f.stem:f.read_bytes() for f in sorted(root.glob("Tr*.lean"))}
deps = {}
theorems = []
for m, data in sources.items():
    text = data.decode("utf-8")
    if re.search(r"\b(sorry|axiom|admit|native_decide|unsafe|sorryAx|implemented_by)\b",text):
        raise SystemExit("Review prohibited token in "+m)
    deps[m] = set(re.findall(r"^import (Tr\w+)",text,re.M))
    ns = []
    for line in text.splitlines():
        if line.startswith("namespace "):
            ns.append(line.split()[1])
        elif line.startswith("end ") and ns and line.split()[1] == ns[-1]:
            ns.pop()
        match = re.match(r"^(?:@\[[^]]+\] )?(?:theorem|lemma) ([^\s:(]+)",line)
        if match:
            theorems.append(".".join([*ns,match[1]]))
    print(sha256(data).hexdigest(),m+".lean",flush=True)
visited = set()
def visit(m):
    if m not in visited:
        visited.add(m)
        for k in deps[m]:
            visit(k)
visit("TripleProof")
if visited != set(sources):
    raise SystemExit("Incomplete project or orphaned modules: "+str(visited ^ set(sources)))
print("Reachable modules:",len(visited),flush=True)
with tempfile.TemporaryDirectory() as tmp:
    wd = Path(tmp)
    env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[wd,*paths])),LEAN_NUM_THREADS="3")
    # leanchecker starts "lean" from this temporary directory, outside the project.
    # Keep both the executable search path and elan on the validated toolchain.
    env["PATH"] = str(lean.parent) + os.pathsep + env.get("PATH", "")
    env["ELAN_TOOLCHAIN"] = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
    if Path(shutil.which("lean", path=env["PATH"]) or "").resolve() != lean.resolve():
        raise RuntimeError("The kernel subprocess would use a different Lean executable.")
    for m, data in sources.items():
        (wd/(m+".lean")).write_bytes(data)
    def run(*cmd):
        job = subprocess.run(cmd,cwd=wd,env=env,encoding="utf-8",errors="replace",
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if job.returncode:
            raise RuntimeError(str(cmd)+"\n"+job.stdout)
        return job.stdout
    def compile_module(m):
        return run(lean,"-j3","-DwarningAsError=true","-o",m+".olean",m+".lean")
    start = time.monotonic()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        active, done, pending = {},set(),set(sources)
        while active or pending:
            for m in sorted(pending):
                if deps[m] <= done and len(active) < args.jobs:
                    active[pool.submit(compile_module,m)] = m
                    pending.remove(m)
            if not active:
                raise RuntimeError("Cyclic imports")
            for future in wait(active,return_when=FIRST_COMPLETED).done:
                m = active.pop(future)
                msg = future.result()
                if msg.strip():
                    print(msg)
                print("PASS",m,flush=True)
                done.add(m)
    print("Rebuilt",len(done),"modules in",round(time.monotonic()-start,1),"seconds",flush=True)
    (wd/"Audit.lean").write_text("import TripleProof\n"+"".join(
        "#print axioms "+t+"\n" for t in theorems),encoding="utf-8")
    output = run(lean,"-j3","-DwarningAsError=true","Audit.lean")
    print(output,flush=True)
    for t in theorems:
        if f"'{t}' does not depend on any axioms" in output:
            continue
        match = re.search(re.escape("'"+t+"'")+r" depends on axioms:\s*\[([^\]]*)\]",output)
        if not match or not set(map(str.strip,match.group(1).split(","))) <= {
                "propext","Classical.choice","Quot.sound"}:
            raise RuntimeError("Unexpected dependencies for "+t)
    print("Axiom reports passed:",len(theorems),flush=True)
    if not args.compile_only:
        env["LEAN_NUM_THREADS"] = "6"
        cmd = ["-v","--fresh","TripleProof"] if args.fresh else ["-v",*sorted(done)]
        print("leanchecker",*cmd,flush=True)
        print(run(checker,*cmd).strip(),flush=True)
        print("Kernel replay passed.",flush=True)
