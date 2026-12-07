"""Adversarial pytest suite for Green14.W_3_19 VdW Modular & RUP SAT Kernels."""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
CERTS_DIR = REPO_ROOT / "certificates"
LEAN_KERNELS = REPO_ROOT / "lean" / "VdW319Kernels.lean"
LEAN_CERTS = REPO_ROOT / "lean" / "VdW319Certs.lean"
TOOLCHAIN_FILE = REPO_ROOT / "lean-toolchain"

sys.path.insert(0, str(SCRIPTS_DIR))
import verify_vdw_w319 as v  # noqa: E402


EXPECTED_CERT_FILES = [
    "C01_vdw_exact_bounds_table.json",
    "C02_verified_lower_witnesses.json",
    "C03_lean_rup_upper_bounds.json",
    "C04_palindrome_symmetry_phase_transition.json",
    "C05_green14_period19_masks_unsat.json",
    "C06_mandatory_low_residues_348_349.json",
    "C07_mod19_reflection_orbits.json",
    "C08_ap3_density_spectrum.json",
    "C09_center_gap_r1_analysis.json",
    "C10_cnf_clause_spectrum.json",
    "C11_exact_upper_unsat_stats.json",
    "C12_modular_periodicity_barriers.json",
    "C13_shift_reflection_invariance.json",
    "C14_schur_vs_vdw_triples.json",
    "C15_lts_green14_w319_metadata.json",
    "C16_adversarial_witness_perturbation.json",
]


def _load_cert(name: str) -> dict:
    with open(CERTS_DIR / name, "r", encoding="utf-8") as fh:
        return json.load(fh)


def _assert_no_floats(obj: object, path: str = "") -> None:
    if isinstance(obj, float):
        raise AssertionError(f"Float found at {path}: {obj}")
    if isinstance(obj, dict):
        for k, val in obj.items():
            _assert_no_floats(val, f"{path}.{k}")
    elif isinstance(obj, list):
        for idx, val in enumerate(obj):
            _assert_no_floats(val, f"{path}[{idx}]")


def test_lean_toolchain_exact_lf() -> None:
    raw = TOOLCHAIN_FILE.read_bytes()
    assert b"\r" not in raw
    assert raw.decode("utf-8") == "leanprover/lean4:v4.36.0\n"


@pytest.mark.parametrize(
    "forbidden",
    ["sorry", "Classical.choice", "Mathlib", "grind", "native_decide", "Lean.ofReduceBool"],
)
def test_lean_files_forbidden_tokens(forbidden: str) -> None:
    for path in (LEAN_KERNELS, LEAN_CERTS):
        text = path.read_text(encoding="utf-8")
        assert forbidden not in text, f"{forbidden} found in {path.name}"


def test_verifier_ast_zero_div_and_zero_float() -> None:
    src = (SCRIPTS_DIR / "verify_vdw_w319.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    banned_imports = {"math", "numpy", "scipy", "mpmath", "random"}
    for node in ast.walk(tree):
        assert not isinstance(node, ast.Div), "ast.Div (/) is forbidden"
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name.split(".")[0] not in banned_imports
        elif isinstance(node, ast.ImportFrom) and node.module:
            assert node.module.split(".")[0] not in banned_imports
        elif isinstance(node, ast.Name):
            assert node.id != "float"
        elif isinstance(node, ast.Constant):
            assert not isinstance(node.value, float)


def test_manifest_exists_and_count() -> None:
    manifest = _load_cert("MANIFEST.json")
    assert manifest["certificate_count"] == 16
    assert manifest["zero_float_exact_q"] is True
    assert sorted(manifest["certificates"].keys()) == sorted(EXPECTED_CERT_FILES)


@pytest.mark.parametrize("fname", EXPECTED_CERT_FILES)
def test_certificate_sha256_bytes_and_no_floats(fname: str) -> None:
    manifest = _load_cert("MANIFEST.json")
    entry = manifest["certificates"][fname]
    raw = (CERTS_DIR / fname).read_bytes()
    assert len(raw) == entry["bytes"]
    assert hashlib.sha256(raw).hexdigest() == entry["sha256"]
    _assert_no_floats(json.loads(raw.decode("utf-8")), fname)


def test_c01_exact_vdw_table() -> None:
    c01 = _load_cert("C01_vdw_exact_bounds_table.json")
    assert c01["W_3_19"] == 349
    assert len(c01["records"]) == 17
    by_k = {r["k"]: r["W_3_k"] for r in c01["records"]}
    assert by_k[3] == 9 and by_k[4] == 18 and by_k[5] == 22
    assert by_k[12] == 135 and by_k[17] == 279 and by_k[18] == 312 and by_k[19] == 349


def test_c02_all_lower_witnesses_independently_verified() -> None:
    c02 = _load_cert("C02_verified_lower_witnesses.json")
    assert c02["all_verified"] is True
    assert c02["witness_count"] == 15
    for rec in c02["records"]:
        bits = [ch == "1" for ch in rec["bitstring"]]
        assert len(bits) == rec["n"] == rec["expected_W_minus_1"]
        assert v.find_first_ap(bits, False, 3) is None
        assert v.find_first_ap(bits, True, rec["k"]) is None


def test_c03_lean_rup_proofs_verified() -> None:
    c03 = _load_cert("C03_lean_rup_upper_bounds.json")
    assert c03["all_verified"] is True
    assert c03["proof_count"] == 3
    by_k = {r["k"]: r for r in c03["records"]}
    assert by_k[3]["rup_steps"] == 16 and by_k[3]["total_hints"] == 119
    assert by_k[4]["rup_steps"] == 49 and by_k[4]["total_hints"] == 708
    assert by_k[5]["rup_steps"] == 124 and by_k[5]["total_hints"] == 1874


def test_c04_palindrome_phase_transition() -> None:
    c04 = _load_cert("C04_palindrome_symmetry_phase_transition.json")
    assert c04["palindromic_k_values"] == [3, 9, 12, 17, 18]
    assert len(c04["palindromic_k_values"]) + len(c04["non_palindromic_k_values"]) == 17


@pytest.mark.parametrize("m", [1342, 12350, 25662, 52286, 131390])
def test_c05_green14_masks_unsat_and_bits(m: int) -> None:
    c05 = _load_cert("C05_green14_period19_masks_unsat.json")
    assert c05["all_unsat"] is True
    rec = next(r for r in c05["records"] if r["mask"] == m)
    assert rec["sat"] is False
    assert rec["covers_1_to_5"] is True
    assert rec["zero_excluded"] is True
    assert rec["drat_proof_lines"] > 10000


def test_c06_mandatory_residues() -> None:
    c06 = _load_cert("C06_mandatory_low_residues_348_349.json")
    assert c06["forced_residues_348"] == [0, 1, 2, 3, 4, 5]
    assert c06["forced_residues_349"] == [0, 1, 2, 3, 4, 5, 6]
    assert c06["new_residue_at_349"] == [6]


def test_c07_mod19_reflection_orbits() -> None:
    c07 = _load_cert("C07_mod19_reflection_orbits.json")
    assert c07["orbit_count"] == 10
    assert c07["fixed_point"] == [3]
    assert c07["all_sums_eq_6_mod_19"] is True


def test_c08_red_density_bounds() -> None:
    c08 = _load_cert("C08_ap3_density_spectrum.json")
    for rec in c08["records"]:
        f = Fraction(rec["red_density_num"], rec["red_density_den"])
        assert Fraction(0, 1) < f <= Fraction(1, 2)


def test_c09_center_gap_r1() -> None:
    c09 = _load_cert("C09_center_gap_r1_analysis.json")
    assert c09["center"] == 174
    assert c09["center_mod_19"] == 3
    assert len(c09["records"]) == 9


def test_c10_cnf_clause_counts() -> None:
    c10 = _load_cert("C10_cnf_clause_spectrum.json")
    assert len(c10["records"]) == 17
    for rec in c10["records"]:
        c3, ck = v.clause_count_exact(rec["k"], rec["n"])
        assert rec["clauses_3ap"] == c3 and rec["clauses_kap"] == ck


def test_c11_exact_thresholds_3_to_8() -> None:
    c11 = _load_cert("C11_exact_upper_unsat_stats.json")
    assert c11["all_exact"] is True
    assert len(c11["records"]) == 6


def test_c12_pure_periodicity_barriers() -> None:
    c12 = _load_cert("C12_modular_periodicity_barriers.json")
    assert c12["all_infeasible"] is True
    assert len(c12["records"]) == 16


def test_c13_dihedral_reflection_and_prefix() -> None:
    c13 = _load_cert("C13_shift_reflection_invariance.json")
    assert c13["all_invariant"] is True
    assert len(c13["records"]) == 15


def test_c14_schur_vs_vdw() -> None:
    c14 = _load_cert("C14_schur_vs_vdw_triples.json")
    for rec in c14["records"]:
        assert rec["schur_distinct_triples"] >= rec["ap3_triples"]


def test_c15_lts_metadata() -> None:
    c15 = _load_cert("C15_lts_green14_w319_metadata.json")
    assert c15["lts_problem_id"] == "Green14.W_3_19"
    assert c15["zero_float_policy"] is True
    assert c15["no_classical_choice"] is True


def test_c16_adversarial_bit_mutations() -> None:
    c16 = _load_cert("C16_adversarial_witness_perturbation.json")
    assert c16["total_probes"] == 60
    assert c16["total_broken"] > 0


@pytest.mark.parametrize("k", [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18])
def test_adversarial_witness_extension_or_prefix(k: int) -> None:
    c02 = _load_cert("C02_verified_lower_witnesses.json")
    rec = next(r for r in c02["records"] if r["k"] == k)
    bits = [ch == "1" for ch in rec["bitstring"]]
    # Shifting / reversing preserves validity
    rev = list(reversed(bits))
    assert v.is_valid_vdw_witness(k, rev)
    # Truncating final element preserves validity
    assert v.is_valid_vdw_witness(k, bits[:-1])


def test_adversarial_corrupt_rup_hint_rejected() -> None:
    cnf = v.make_vdw_cnf(3, 9)
    # Empty proof must fail
    assert v.verify_rup_proof_exact(cnf, []) is False
    # Claiming empty clause with bogus hint must fail
    assert v.verify_rup_proof_exact(cnf, [([], [0])]) is False
