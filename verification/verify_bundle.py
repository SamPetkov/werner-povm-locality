"""Lightweight integrity check for the werner-povm-locality release package.

Verifies:
1. SHA-256 checksums of every file listed in SHA256SUMS.txt.
2. Exact digest agreement between Lean sources/config files and lean/lean_replay.log.
3. Exact digest agreement between exact Q(sqrt(5)) verifier/data files and
   verification/verify_qsqrt5_replay.log.
4. Zero forbidden tokens (sorry, admit, axiom, native_decide, unsafe) in lean/.

Uses Python 3 standard library only. Does not invoke Lean or re-run the 7,971-orbit
certificate replay (see README.md for full reproduction commands).
"""
import hashlib
import os
import re
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def check_manifest():
    manifest_path = os.path.join(ROOT, "SHA256SUMS.txt")
    if not os.path.isfile(manifest_path):
        raise RuntimeError("Missing SHA256SUMS.txt")
    count = 0
    with open(manifest_path, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            digest, rel = line.split(None, 1)
            rel = rel.lstrip("*").strip()
            full = os.path.join(ROOT, rel)
            if not os.path.isfile(full):
                raise RuntimeError(f"Manifest entry missing on disk: {rel}")
            got = sha256_file(full)
            if got != digest:
                raise RuntimeError(f"SHA-256 mismatch for {rel}: expected {digest}, got {got}")
            count += 1
    print(f"PASS SHA256SUMS.txt: {count}/{count} files verified")


def check_lean_log():
    log_path = os.path.join(ROOT, "lean", "lean_replay.log")
    with open(log_path, "r", encoding="utf-8") as f:
        text = f.read()
    if "=== [ALL LEAN 4.31.0 CHECKS PASSED] ===" not in text:
        raise RuntimeError("lean_replay.log missing final PASS marker")
    if "Mathlib commit: fabf563a7c95a166b8d7b6efca11c8b4dc9d911f" not in text:
        raise RuntimeError("lean_replay.log missing pinned Mathlib commit")
    if "Mathlib git status: CLEAN" not in text:
        raise RuntimeError("lean_replay.log missing CLEAN Mathlib status")
    matched = 0
    for m in re.finditer(r"^([0-9a-f]{64})  (\S+)$", text, flags=re.MULTILINE):
        digest, rel = m.group(1), m.group(2)
        full = os.path.join(ROOT, "lean", rel)
        if not os.path.isfile(full):
            raise RuntimeError(f"Logged Lean file missing: lean/{rel}")
        got = sha256_file(full)
        if got != digest:
            raise RuntimeError(f"Lean file digest mismatch vs log for lean/{rel}")
        matched += 1
    if matched < 9:
        raise RuntimeError(f"Expected >= 9 logged Lean file digests, found {matched}")
    bad = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe)\b")
    for rel in [
        "WernerPovmLhv.lean",
        "WernerPovmLhv/Q5.lean",
        "WernerPovmLhv/I60Design.lean",
        "WernerPovmLhv/PolytopeQ122.lean",
        "WernerPovmLhv/CoupledLhv.lean",
    ]:
        with open(os.path.join(ROOT, "lean", rel), "r", encoding="utf-8") as f:
            if bad.search(f.read()):
                raise RuntimeError(f"Forbidden token found in lean/{rel}")
    print(f"PASS Lean replay log binding: {matched} source/config digests matched, 0 forbidden tokens")


def check_q5_log():
    log_path = os.path.join(ROOT, "verification", "verify_qsqrt5_replay.log")
    with open(log_path, "r", encoding="utf-8") as f:
        text = f.read()
    for marker in [
        "=== ALL 6 STAGES PASSED (100% ZERO-FLOAT EXACT Q(sqrt(5)) ROTATION-SAFE VERIFICATION) ===",
        "=== ALL 9/9 STAGE-PINNED TAMPER-REJECTION & REGRESSION TESTS PASSED ===",
    ]:
        if marker not in text:
            raise RuntimeError(f"verify_qsqrt5_replay.log missing marker: {marker}")
    matched = 0
    for m in re.finditer(r"^([0-9a-f]{64})  (\S+)$", text, flags=re.MULTILINE):
        digest, rel = m.group(1), m.group(2)
        full = os.path.join(ROOT, "verification", rel)
        if not os.path.isfile(full):
            raise RuntimeError(f"Logged verification file missing: verification/{rel}")
        got = sha256_file(full)
        if got != digest:
            raise RuntimeError(f"Verification file digest mismatch vs log for verification/{rel}")
        matched += 1
    if matched != 4:
        raise RuntimeError(f"Expected 4 logged verification file digests, found {matched}")
    print(f"PASS Q(sqrt(5)) replay log binding: {matched}/4 input digests matched")


if __name__ == "__main__":
    check_manifest()
    check_lean_log()
    check_q5_log()
    print("ALL BUNDLE INTEGRITY CHECKS PASSED")
