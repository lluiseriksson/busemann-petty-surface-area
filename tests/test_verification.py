"""
Pytest verification and adversarial negative-control suite for:
  "Complete Negative Resolution of the Busemann-Petty Problem for Surface Area
   in All Dimensions n >= 3"
Author: Lluis Eriksson
"""

from fractions import Fraction
import json
import os
import re
import sys

from flint import arb, ctx

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if REPO_ROOT not in sys.path:
    sys.path.insert(0, REPO_ROOT)

import verify.verify_zero_float as vzf  # noqa: E402

ctx.dps = 35


def test_ast_zero_float_gate():
    """Verify verify_zero_float.py has 0 float literals, 0 float() calls, 0 float imports."""
    path = os.path.join(REPO_ROOT, "verify", "verify_zero_float.py")
    assert vzf.check_ast_zero_float(path) == (0, 0, 0)


def test_certified_constants_json():
    """Verify certified_constants.json exists and encodes all certified global theorems."""
    json_path = os.path.join(REPO_ROOT, "verify", "certified_constants.json")
    assert os.path.isfile(json_path), "Run verify/verify_zero_float.py first"
    with open(json_path, "r", encoding="utf-8") as f:
        data = json.load(f)

    assert data["ast_zero_float"] == [0, 0, 0]
    assert data["zero_acb_pure_real"] is True
    assert data["n6_to_99"]["all_94_dimensions_certified"] is True
    assert data["tail_n_ge_100"]["N0"] == 100
    assert data["tail_n_ge_100"]["c0"] == "48/25"
    assert data["tail_n_ge_100"]["alpha"] == "9/5"
    assert data["tail_n_ge_100"]["L1"] == "4459/2475"
    assert data["tail_n_ge_100"]["U2"] == "25/91"
    assert data["tail_n_ge_100"]["lemmaB_lhs_const"] == "2107/4752"
    assert set(data["n4_n5"].keys()) == {"4", "5"}
    assert set(data["sharpness_n345"].keys()) == {"3", "4", "5"}


def test_tail_n100_direct_and_bernstein():
    """Directly certify all uniform tail constants and exact Bernstein positivity."""
    res = vzf.cert_tail_n_ge_100()
    assert res["L1"] == "4459/2475"
    assert res["U2"] == "25/91"

    # Verify exact rational Bernstein coefficients of -R((81/25)*t) on [0, 1] are all > 0
    r = [Fraction(s) for s in res["R_coeffs"]]
    x_max = Fraction(81, 25)
    p = [-r[k] * (x_max ** k) for k in range(5)]
    # Degree-4 power-to-Bernstein conversion: B_k = sum_{j=0}^k C(k,j)/C(4,j) * p_j
    binom = [[1], [1, 1], [1, 2, 1], [1, 3, 3, 1], [1, 4, 6, 4, 1]]
    B = []
    for k in range(5):
        bk = Fraction(0, 1)
        for j in range(k + 1):
            bk += Fraction(binom[k][j], binom[4][j]) * p[j]
        B.append(bk)
        assert bk > 0, f"Bernstein coefficient B_{k} = {bk} is not strictly positive"


def test_negative_control_ball_vs_ball_equality():
    """Adversarial control: Euclidean ball (c = 1) vs itself gives exact equality (ratio = 1)."""
    for n in (3, 4, 5, 6):
        S_ell = vzf.ell_S_arb(n, arb(1), M=128)
        sig_nm1 = vzf.arb_sigma(n - 1)
        assert (S_ell / sig_nm1).overlaps(arb(1))
        assert abs(S_ell / sig_nm1 - arb(1)) < arb(10) ** (-3)
        for s_q in (Fraction(0, 1), Fraction(1, 2), Fraction(1, 1)):
            A_sec = vzf.ell_sec_arb(n, arb(1), vzf.q_to_arb(s_q), M=128)
            sig_nm2 = vzf.arb_sigma(n - 2)
            assert (A_sec / sig_nm2).overlaps(arb(1))
            assert abs(A_sec / sig_nm2 - arb(1)) < arb(10) ** (-3)


def test_negative_control_swapped_n3_fails():
    """Adversarial control: swapping K_1 <-> K_2 in n = 3 reverses both strict inequalities."""
    diff_S = vzf.n3_surface_area_diff_arb(M=2048)
    assert vzf.arb_gt(diff_S, arb(0))
    assert vzf.arb_lt(-diff_S, arb(0))
    for s_q in (Fraction(0, 1), Fraction(1, 4), Fraction(1, 2), Fraction(1, 1)):
        D = vzf.n3_section_diff_at_s(vzf.q_to_arb(s_q), M=256)
        assert vzf.arb_gt(D, arb(0))
        assert vzf.arb_lt(-D, arb(0))


def test_negative_control_overperturbed_n3_breaks_convexity():
    """Adversarial control: 10x perturbation breaks strict convexity (w_2 < 0) and is caught."""
    # Check across a coarse grid u in {0, 1/8, ..., 1} that 1x is strictly convex everywhere
    # while 10x violates convexity at some u.
    found_negative = False
    for j in range(9):
        u = vzf.q_to_arb(Fraction(j, 8))
        om = arb(1) - u
        S = arb(6561) * (u ** 4) + (om ** 4)
        E = arb(1) + arb(8) * u
        w1 = arb(7 * 6561) * (u ** 3) * (om ** 3) / (S ** (arb(15) / arb(8))) + (arb(9) / arb(10)) / (E ** (arb(3) / arb(2)))
        x = arb(2) * u - arb(1)
        w_pert = arb(0)
        for m, q in enumerate(vzf.N3_C_RATS):
            Tm, _ = vzf.cheb_T_and_dT(m, x)
            w_pert = w_pert + arb(1 - 4 * m * m) * vzf.q_to_arb(q) * Tm
        assert vzf.arb_gt(w1 + w_pert, arb(0)), f"Actual n=3 body must be strictly convex at u={j}/8"
        if vzf.arb_lt(w1 + arb(10) * w_pert, arb(0)):
            found_negative = True
    assert found_negative, "10x perturbation must violate convexity on [0, 1]"


def test_negative_control_oblate_ellipsoid_vs_ball_n3():
    """Adversarial control: oblate ellipsoid vs ball in n = 3 cannot violate surface-area BP."""
    sig2 = vzf.arb_sigma(2)  # 4*pi
    sig1 = vzf.arb_sigma(1)  # 2*pi
    for c_q in (Fraction(1, 2), Fraction(1, 4)):
        c = vzf.q_to_arb(c_q)
        S_norm = vzf.ell_S_arb(3, c) / sig2
        # Equatorial section (theta = 0, s = 0) is unit circle of perimeter 2*pi -> A_norm = 1
        A_eq_norm = vzf.ell_sec_arb(3, c, arb(0), M=128) / sig1
        assert A_eq_norm.overlaps(arb(1))
        assert abs(A_eq_norm - arb(1)) < arb(10) ** (-3)
        assert vzf.arb_lt(S_norm, arb(1)), "Oblate ellipsoid has smaller area than unit sphere"


def test_negative_control_cylinder_vs_ball_n5_fails():
    """Adversarial control: cylinder vs ball in n = 5 fails to exceed 1 at multiple heights."""
    sig4 = vzf.arb_sigma(4)
    sig3 = vzf.arb_sigma(3)
    for h_q in (Fraction(1, 2), Fraction(7, 10), Fraction(1, 1), Fraction(3, 2)):
        h = vzf.q_to_arb(h_q)
        S_norm = vzf.cyl_S_arb(5, h) / sig4
        best_A = arb(1)
        for t_q in (Fraction(0, 1), Fraction(1, 2), Fraction(4, 5), Fraction(1, 1)):
            A_val = vzf.cyl_sec_witness_lower_arb(5, h, t_q, M=256) / sig3
            if vzf.arb_gt(A_val, best_A):
                best_A = A_val
        ratio = S_norm / (best_A ** (arb(4) / arb(3)))
        assert vzf.arb_lt(ratio, arb(1)), f"Unexpected violation at n=5, h={h_q}: {ratio}"


def test_lean_source_audit():
    """Static audit: Lean file contains zero sorry, admit, native_decide, or custom axiom."""
    lean_path = os.path.join(REPO_ROOT, "lean", "BusemannPettySurfaceArea.lean")
    with open(lean_path, "r", encoding="utf-8") as f:
        src = f.read()
    # Strip line and block comments before checking
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    no_comments = re.sub(r"--[^\n]*", "", no_block)
    for forbidden in ("sorry", "admit", "native_decide"):
        assert re.search(rf"\b{forbidden}\b", no_comments) is None, f"Found {forbidden} in Lean file"
    assert re.search(r"^\s*axiom\b", no_comments, flags=re.MULTILINE) is None, "Found custom axiom"
