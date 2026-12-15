"""Check the supplied artifacts against their SHA-256 manifest."""
from hashlib import sha256
from pathlib import Path
base = Path(__file__).resolve().parent
items = (base / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
for line in items:
    expected, filename = line.split("  ",1)
    target=(base/filename).resolve()
    if not target.is_relative_to(base) or sha256(target.read_bytes()).hexdigest()!=expected:
        raise SystemExit("Failed integrity check for "+filename)
print("Verified",len(items),"file digests.")
