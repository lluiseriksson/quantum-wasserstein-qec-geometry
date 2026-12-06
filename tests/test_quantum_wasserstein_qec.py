"""Zero-float pytest suite for Exact Quantum Wasserstein-1 Geometry."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import sympy as sp
import verify_quantum_wasserstein_qec as vq


def test_zero_float_ast_clean() -> None:
    files = [
        ROOT / "scripts" / "verify_quantum_wasserstein_qec.py",
        Path(__file__).resolve(),
    ]
    assert vq.audit_zero_float_ast(files) == "ZERO_FLOAT_AST_CLEAN"


def test_theorem_2_2_qec_distance_law() -> None:
    res = vq.verify_theorem_2_2_qec_codes()
    assert res["422_dual"] == sp.Integer(2)
    assert res["422_primal"] == sp.Integer(2)
    assert res["513_dual"] == sp.Integer(3)
    assert res["513_primal"] == sp.Integer(3)


def test_theorem_3_1_krylov_stabilizer_ame43_w3() -> None:
    res = vq.verify_theorem_3_1_krylov_stabilizer_and_w3()
    assert res["ame43_w1"] == sp.Rational(128, 81)
    assert sp.simplify(res["w3_exact"] - (sp.Integer(11) + sp.sqrt(33)) * sp.Rational(1, 16)) == 0
    assert res["graph_states"]["C5_AME52"] == sp.Rational(3, 2)
    assert res["graph_states"]["T5_fork"] == sp.Rational(25, 16)
    assert res["graph_states"]["K14"] == sp.Rational(51, 32)


def test_theorem_4_1_ghz_coherence_surplus() -> None:
    res = vq.verify_theorem_4_1_ghz_coherence()
    assert res["GHZ_2_2"] == sp.Rational(3, 4)
    assert res["GHZ_3_2"] == sp.Rational(7, 8)
    assert res["GHZ_4_2"] == sp.Rational(21, 16)
    assert res["GHZ_2_3"] == sp.Rational(8, 9)


def test_theorem_5_1_schmidt_geometry_and_inversion() -> None:
    res = vq.verify_theorem_5_1_schmidt_geometry()
    assert res["thm5a_d2_d3_primal_dual_verified"] is True
    assert res["thm5b_d3_primal_dual_verified"] is True
    assert sp.simplify(res["phi3_00"] - res["phi3_01"]) > 0


def test_theorem_6_1_werner_holevo_amplification() -> None:
    res = vq.verify_theorem_6_1_werner_holevo()
    assert res["d=2"]["ratio_isotropic"] == sp.Integer(1)
    assert res["d=3"]["ratio_isotropic"] == sp.Rational(3, 4)
    assert sp.simplify(res["d=3"]["amp_clock"] - sp.sqrt(3)) == 0
    assert sp.simplify(res["d=4"]["amp_clock"] - (sp.Integer(1) + sp.sqrt(2))) == 0
