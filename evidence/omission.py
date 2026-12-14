"""Test two structurally valid omissions on the smallest calibration proof."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from struct import unpack_from, pack
a = Path("3-4-3.proof").read_bytes()
b,z,m = unpack_from("<HHH", a)
end = 6 + 2*m
if a[end:end+2] != bytes(2) or m == 0:
    raise ValueError("expected nonempty vertex list and no children")
with TemporaryDirectory() as d:
    p = Path(d)/"challenge"
    for label, data in [
        ("delete one full orbit record", a[end+2:]),
        ("erase all candidates at one leaf", pack("<HHHH", b,z,0,0)+a[end+2:])]:
        p.write_bytes(data)
        r=run(["./peel","3","4","3",str(p)],capture_output=True,text=True)
        print(label, r.stderr.strip())
        if r.returncode != 1 or "missing orbit or cyclic omission" not in r.stderr:
            raise RuntimeError("did not reject on coverage")
