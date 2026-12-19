"""Check the conditional proof against a locally available official statement.

Only definitions and the positive target type are read. The two benchmark
declarations and placeholder proofs are never given to Lean.
"""
import hashlib
from pathlib import Path
import argparse, tempfile, subprocess, re

HERE = Path(__file__).resolve().parent
ap = argparse.ArgumentParser()
ap.add_argument('statement', type=Path)
ap.add_argument('mathlib', type=Path)
args = ap.parse_args()
raw = args.statement.read_bytes()
digest = hashlib.sha256(raw).hexdigest()
assert digest == '3de26ec820bb7eb0262a8f5cd8a1124fb5d80c891d7675620f1d49fb7dee1667'
print('PC-000285 statement SHA-256',digest,flush=True)
lines = raw.decode().splitlines()
header = '\n'.join(lines[26:109])
target = '\n'.join(lines[116:]).split(':= by')[0].rstrip()
assert 'SpacelikeSeparatedAtLeast' in target and 'chshVacuumValue' in target
imports = """import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
"""
geometry = (HERE/'Cylinders.lean').read_text()
body = (HERE/'Field.inc').read_text()
assert body.count('@@GOAL@@') == 1
source = '\n'.join((imports,geometry,header,body.replace('@@GOAL@@',target)))
assert not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b', '\n'.join(
    s.split('--')[0] for s in re.sub(r'/-.*?-/','',source,flags=re.S).splitlines()))
with tempfile.TemporaryDirectory() as folder:
    src = Path(folder)/'Bridge.lean'
    src.write_text(source)
    print('binding starts at line',source[:source.index('namespace Field285')].count('\n')+1,flush=True)
    subprocess.run(['lake','env','lean',str(src)],cwd=args.mathlib,check=True)
print('PASS conditional statement with the original positive conclusion')
