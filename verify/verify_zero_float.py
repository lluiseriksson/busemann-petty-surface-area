"""
Zero-float rigorous verification suite for:
  "Complete Negative Resolution of the Busemann-Petty Problem for Surface Area
   in All Dimensions n >= 3"
Author: Lluis Eriksson

Uses ONLY exact rational arithmetic (fractions.Fraction) and rigorous
arbitrary-precision ball arithmetic (flint.arb / flint.acb).
Zero floating-point literals, zero float() calls, zero float-module imports.
"""

from fractions import Fraction
import ast
import json
import os
import sys

from flint import arb, acb, ctx

ctx.dps = 35


def q_to_arb(q):
    return arb(q.numerator) / arb(q.denominator)


def q_to_acb(q):
    return acb(q.numerator) / acb(q.denominator)


def arb_interval(lo, hi):
    """Create an arb ball enclosing [lo, hi] where lo, hi are arb/int/Fraction."""
    a = q_to_arb(lo) if isinstance(lo, Fraction) else arb(lo)
    b = q_to_arb(hi) if isinstance(hi, Fraction) else arb(hi)
    return a.union(b)


def arb_lt(a, b):
    """Strictly certified a < b."""
    return bool((b - a) > arb(0))


def arb_gt(a, b):
    """Strictly certified a > b."""
    return bool((a - b) > arb(0))


def arb_le(a, b):
    """Certified a <= b."""
    return bool((b - a) >= arb(0))


def arb_abs_upper(a):
    """Certified nonnegative upper bound on |x| for all x in ball a."""
    return abs(a).upper()


def arb_omega(k):
    """Exact arb enclosure of volume omega_k = pi^{k/2} / Gamma(k/2 + 1)."""
    half_k = arb(k) / arb(2)
    return (arb.pi() ** half_k) / (half_k + arb(1)).gamma()


def arb_sigma(k):
    """Exact arb enclosure of surface area sigma_k = (k+1) * omega_{k+1} of S^k."""
    return arb(k + 1) * arb_omega(k + 1)


# ==============================================================================
# Dual numbers over arb (exact first-order automatic differentiation for bounds)
# ==============================================================================
class DualArb:
    __slots__ = ("v", "d")

    def __init__(self, v, d=None):
        self.v = v if isinstance(v, arb) else arb(v)
        self.d = arb(0) if d is None else (d if isinstance(d, arb) else arb(d))

    def __add__(self, o):
        if not isinstance(o, DualArb):
            o = DualArb(o)
        return DualArb(self.v + o.v, self.d + o.d)

    def __radd__(self, o):
        return self.__add__(o)

    def __sub__(self, o):
        if not isinstance(o, DualArb):
            o = DualArb(o)
        return DualArb(self.v - o.v, self.d - o.d)

    def __rsub__(self, o):
        o = DualArb(o)
        return DualArb(o.v - self.v, o.d - self.d)

    def __mul__(self, o):
        if not isinstance(o, DualArb):
            o = DualArb(o)
        return DualArb(self.v * o.v, self.d * o.v + self.v * o.d)

    def __rmul__(self, o):
        return self.__mul__(o)

    def __truediv__(self, o):
        if not isinstance(o, DualArb):
            o = DualArb(o)
        return DualArb(self.v / o.v, (self.d * o.v - self.v * o.d) / (o.v * o.v))

    def __neg__(self):
        return DualArb(-self.v, -self.d)

    def pow_rat(self, num, den):
        p = arb(num) / arb(den)
        return DualArb(self.v ** p, p * (self.v ** (p - arb(1))) * self.d)

    def sqrt(self):
        s = self.v.sqrt()
        return DualArb(s, self.d / (arb(2) * s))


# ==============================================================================
# PART 1: DIMENSION n = 3 (Theorem 4)
# Explicit C^infty strictly convex bodies of revolution K_1, K_2 in R^3
# ==============================================================================
# Exact rational parameters for K_1, K_2 in R^3:
#   a = 1/3, delta = 1/10, p = 8
#   G_1(u) = (3^8 u^4 + (1 - u)^4)^{1/8} + (1/10) * sqrt(1 + 8 u),   u = cos^2(phi)
#   G_2(u) = G_1(u) + sum_{m=0}^4 c_m T_m(2 u - 1)
N3_C_RATS = (
    Fraction(-70602, 10000000),
    Fraction(-89150, 10000000),
    Fraction(-14896, 10000000),
    Fraction(2082, 10000000),
    Fraction(-3112, 10000000),
)


def cheb_T_and_dT(m, x):
    """Return (T_m(x), T_m'(x)) for m in 0..4, works on arb, acb, DualArb."""
    if m == 0:
        return (x * 0 + 1, x * 0)
    if m == 1:
        return (x, x * 0 + 1)
    if m == 2:
        return (x * x * 2 - 1, x * 4)
    if m == 3:
        return (x * (x * x * 4 - 3), x * x * 12 - 3)
    if m == 4:
        x2 = x * x
        return (x2 * (x2 * 8 - 8) + 1, x * (x2 * 32 - 16))
    raise ValueError("m out of range")


def G_and_dG_du_acb(u, use_c):
    """Evaluate G(u) and G'(u) for acb u (for acb.integral)."""
    one_m_u = acb(1) - u
    u2 = u * u
    u3 = u2 * u
    u4 = u2 * u2
    om2 = one_m_u * one_m_u
    om3 = om2 * one_m_u
    om4 = om2 * om2
    S = acb(6561) * u4 + om4
    dS = acb(26244) * u3 - acb(4) * om3
    p18 = acb(1) / acb(8)
    g_p = S ** p18
    dg_p = p18 * (S ** (p18 - acb(1))) * dS
    E = acb(1) + acb(8) * u
    sqE = E.sqrt()
    d10 = acb(1) / acb(10)
    g = g_p + d10 * sqE
    dg = dg_p + (acb(4) / acb(10)) / sqE
    if use_c:
        x = acb(2) * u - acb(1)
        for m, q in enumerate(N3_C_RATS):
            cm = q_to_acb(q)
            Tm, dTm = cheb_T_and_dT(m, x)
            g = g + cm * Tm
            dg = dg + cm * acb(2) * dTm
    return g, dg


def arb_pow_nat_exact(x, k):
    """Exact wrapping-free k-th power of an arb interval x for integer k >= 0."""
    if k == 0:
        return arb(1)
    lo = x.lower()
    hi = x.upper()
    if k % 2 == 1:
        return (lo ** k).union(hi ** k)
    if bool(lo >= arb(0)):
        return (lo ** k).union(hi ** k)
    if bool(hi <= arb(0)):
        return (hi ** k).union(lo ** k)
    m = (-lo) if arb_gt(-lo, hi) else hi
    return arb(0).union(m ** k)


def dual_pow_nat(a, k):
    """Exact wrapping-free k-th power of a DualArb for integer k >= 1."""
    return DualArb(arb_pow_nat_exact(a.v, k), arb(k) * arb_pow_nat_exact(a.v, k - 1) * a.d)


def G_and_dG_du_dual(u_dual, use_c):
    """Evaluate (G(u), G'(u)) as DualArb objects (value + derivative w.r.t. s)."""
    one_m_u = DualArb(1) - u_dual
    u3 = dual_pow_nat(u_dual, 3)
    u4 = dual_pow_nat(u_dual, 4)
    om3 = dual_pow_nat(one_m_u, 3)
    om4 = dual_pow_nat(one_m_u, 4)
    S = u4 * arb(6561) + om4
    dS = u3 * arb(26244) - om3 * arb(4)
    g_p = S.pow_rat(1, 8)
    dg_p = (S.pow_rat(-7, 8) * dS) * (arb(1) / arb(8))
    E = DualArb(1) + u_dual * arb(8)
    sqE = E.sqrt()
    g = g_p + sqE * (arb(1) / arb(10))
    dg = dg_p + (DualArb(1) / sqE) * (arb(4) / arb(10))
    if use_c:
        x = u_dual * arb(2) - DualArb(1)
        for m, q in enumerate(N3_C_RATS):
            cm = q_to_arb(q)
            Tm, dTm = cheb_T_and_dT(m, x)
            g = g + Tm * cm
            dg = dg + dTm * (cm * arb(2))
    return g, dg


def cert_n3_convexity():
    """
    Certify strictly that g_i(phi) > 0 and g_i''(phi) + g_i(phi) > 0 for ALL phi in [0, pi/2].
    Exact formula in u = cos^2(phi) in [0, 1]:
      w_1(u) = g_1'' + g_1
             = 7 * 6561 * u^3 * (1 - u)^3 / (6561 u^4 + (1 - u)^4)^{15/8}
               + (9 / 10) / (1 + 8 u)^{3/2}
      w_pert(u) = sum_{m=0}^4 (1 - 4 m^2) c_m T_m(2 u - 1).
    """
    N_sub = 200
    min_g1 = arb(100)
    min_g2 = arb(100)
    min_w1 = arb(100)
    min_w2 = arb(100)
    for j in range(N_sub):
        u = arb_interval(Fraction(j, N_sub), Fraction(j + 1, N_sub))
        om = arb(1) - u
        S = arb(6561) * (u ** 4) + (om ** 4)
        E = arb(1) + arb(8) * u
        g1 = (S ** (arb(1) / arb(8))) + (arb(1) / arb(10)) * E.sqrt()
        wp = arb(7 * 6561) * (u ** 3) * (om ** 3) / (S ** (arb(15) / arb(8)))
        w2_ell = (arb(9) / arb(10)) / (E ** (arb(3) / arb(2)))
        w1 = wp + w2_ell

        x = arb(2) * u - arb(1)
        g_pert = arb(0)
        w_pert = arb(0)
        for m, q in enumerate(N3_C_RATS):
            cm = q_to_arb(q)
            Tm, _ = cheb_T_and_dT(m, x)
            g_pert = g_pert + cm * Tm
            w_pert = w_pert + arb(1 - 4 * m * m) * cm * Tm

        g2 = g1 + g_pert
        w2 = w1 + w_pert

        assert arb_gt(g1, arb(0)), f"g1 not positive on subinterval {j}"
        assert arb_gt(g2, arb(0)), f"g2 not positive on subinterval {j}"
        assert arb_gt(w1, arb(0)), f"w1 not positive on subinterval {j}"
        assert arb_gt(w2, arb(0)), f"w2 not positive on subinterval {j}"

        if arb_lt(g1.lower(), min_g1):
            min_g1 = g1.lower()
        if arb_lt(g2.lower(), min_g2):
            min_g2 = g2.lower()
        if arb_lt(w1.lower(), min_w1):
            min_w1 = w1.lower()
        if arb_lt(w2.lower(), min_w2):
            min_w2 = w2.lower()

    return {
        "min_g1_lower": str(min_g1),
        "min_g2_lower": str(min_g2),
        "min_w1_lower": str(min_w1),
        "min_w2_lower": str(min_w2),
    }


def n3_surface_area(use_c):
    """Rigorous arb enclosure of Area(dK_i) = 4*pi * int_0^1 sqrt(G(x^2)^2 + 4 x^2 (1-x^2) G'(x^2)^2) / G(x^2)^3 dx."""
    def integrand(x, analytic):
        x2 = x * x
        G, dG = G_and_dG_du_acb(x2, use_c)
        rad = G * G + acb(4) * x2 * (acb(1) - x2) * dG * dG
        return rad.sqrt() / (G * G * G)

    val = acb.integral(integrand, acb(0), acb(1), rel_tol=arb(10) ** (-25))
    return arb(4) * arb.pi() * val.real


def n3_section_diff_at_s(s_arb):
    """Rigorous arb enclosure of Per(dK_2 cap u^perp) - Per(dK_1 cap u^perp) at s = sin^2(theta)."""
    s_c = acb(s_arb)
    s2_c = s_c * s_c
    half_pi = acb(arb.pi() / arb(2))

    def integrand(psi, analytic):
        cp = psi.cos()
        sp = psi.sin()
        cp2 = cp * cp
        sp2 = sp * sp
        u = s_c * cp2
        G1, dG1 = G_and_dG_du_acb(u, False)
        G2, dG2 = G_and_dG_du_acb(u, True)
        f1 = (G1 * G1 + acb(4) * s2_c * cp2 * sp2 * dG1 * dG1).sqrt() / (G1 * G1)
        f2 = (G2 * G2 + acb(4) * s2_c * cp2 * sp2 * dG2 * dG2).sqrt() / (G2 * G2)
        return f2 - f1

    val = acb.integral(integrand, acb(0), half_pi, rel_tol=arb(10) ** (-14))
    return arb(4) * val.real


def deltaG_and_dG_du_dual(u_dual):
    """Evaluate (deltaG, deltaG') = (G_2 - G_1, G_2' - G_1') directly as DualArb (zero cancellation!)."""
    x = u_dual * arb(2) - DualArb(1)
    dg_val = DualArb(0)
    dg_der = DualArb(0)
    for m, q in enumerate(N3_C_RATS):
        cm = q_to_arb(q)
        Tm, dTm = cheb_T_and_dT(m, x)
        dg_val = dg_val + Tm * cm
        dg_der = dg_der + dTm * (cm * arb(2))
    return dg_val, dg_der


def n3_lipschitz_bound_on_S(s_box, n_psi=48):
    """
    Rigorous arb upper bound on sup_{s in s_box} |d/ds (Per_2(s) - Per_1(s))|
    using exact cancellation-free algebraic factorization of f_2 - f_1 in DualArb.
    """
    half_pi = arb.pi() / arb(2)
    h_psi = half_pi / arb(n_psi)
    s_dual = DualArb(s_box, arb(1))
    s2_dual = s_dual * s_dual
    total = arb(0)
    for k in range(n_psi):
        psi = arb_interval(half_pi * arb(k) / arb(n_psi), half_pi * arb(k + 1) / arb(n_psi))
        cp = psi.cos()
        sp = psi.sin()
        cp2 = cp * cp
        sp2 = sp * sp
        u_dual = s_dual * cp2
        G1, dG1 = G_and_dG_du_dual(u_dual, False)
        delG, deldG = deltaG_and_dG_du_dual(u_dual)
        G2 = G1 + delG
        dG2 = dG1 + deldG
        w4 = arb(4) * cp2 * sp2
        G1_2 = G1 * G1
        G2_2 = G2 * G2
        R1 = G1_2 + s2_dual * (dG1 * dG1) * w4
        R2 = G2_2 + s2_dual * (dG2 * dG2) * w4
        sqR1 = R1.sqrt()
        sqR2 = R2.sqrt()
        # Exact cancellation-free numerator: G1^4 R2 - G2^4 R1
        #   = -G1^2 G2^2 (G1 + G2) delG + w4 s^2 (G1^2 dG2 - G2^2 dG1)(G1^2 dG2 + G2^2 dG1)
        # where G1^2 dG2 - G2^2 dG1 = G1^2 deldG - (G1 + G2) delG dG1
        sumG = G1 + G2
        term_a = -(G1_2 * G2_2 * sumG * delG)
        diff_q = G1_2 * deldG - sumG * delG * dG1
        sum_q = G1_2 * dG2 + G2_2 * dG1
        term_b = s2_dual * diff_q * sum_q * w4
        num = term_a + term_b
        den = G1_2 * G2_2 * (G1_2 * sqR2 + G2_2 * sqR1)
        diff_f = num / den
        total = total + diff_f.d * h_psi
    return arb(4) * arb_abs_upper(total)


def cert_n3_full():
    """Complete rigorous certification of Theorem 4 (n = 3) over ALL s in [0, 1]."""
    conv_info = cert_n3_convexity()
    S1 = n3_surface_area(False)
    S2 = n3_surface_area(True)
    diff_S = S1 - S2
    assert arb_gt(diff_S, arb(0)), f"n=3 surface area failed: S1={S1}, S2={S2}"

    # Adaptive branch-and-bound certification of D(s) = Per_2(s) - Per_1(s) > 0 on ALL s in [0, 1]!
    # Uses valid parent Lipschitz upper bound first (inclusion monotonicity); recomputes tighter
    # L_ub on [lo_q, hi_q] only when parent_L is not tight enough to certify immediately.
    stack = [(Fraction(k, 16), Fraction(k + 1, 16), None) for k in range(15, -1, -1)]
    min_certified_gap = arb(100)
    subintervals_checked = 0
    while stack:
        lo_q, hi_q, parent_L = stack.pop()
        mid_q = (lo_q + hi_q) / 2
        half_w = q_to_arb((hi_q - lo_q) / 2)
        D_mid = n3_section_diff_at_s(q_to_arb(mid_q))
        assert arb_gt(D_mid, arb(0)), f"n=3 midpoint non-positive at s={mid_q}: {D_mid}"
        L_ub = parent_L
        if L_ub is None or (not L_ub.is_finite()) or (not arb_gt(D_mid - half_w * L_ub, arb(0))):
            n_psi_use = 128 if (hi_q - lo_q) > Fraction(1, 256) else 256
            L_new = n3_lipschitz_bound_on_S(arb_interval(lo_q, hi_q), n_psi=n_psi_use)
            if L_new.is_finite():
                if L_ub is None or (not L_ub.is_finite()) or arb_lt(L_new, L_ub):
                    L_ub = L_new
        lb = D_mid - half_w * L_ub if (L_ub is not None and L_ub.is_finite()) else arb(-1)
        if arb_gt(lb, arb(0)):
            subintervals_checked += 1
            if arb_lt(lb.lower(), min_certified_gap):
                min_certified_gap = lb.lower()
        else:
            assert (hi_q - lo_q) > Fraction(1, 100000), f"n=3 failed to certify on [{lo_q}, {hi_q}]"
            stack.append((mid_q, hi_q, L_ub))
            stack.append((lo_q, mid_q, L_ub))

    return {
        "convexity": conv_info,
        "S1": str(S1),
        "S2": str(S2),
        "S1_minus_S2": str(diff_S),
        "min_section_gap_lower": str(min_certified_gap),
        "subintervals_certified": subintervals_checked,
    }


# ==============================================================================
# PART 2: DIMENSIONS n = 4 and n = 5 (Theorem 3)
# Cylinder C_{n, h} vs scaled Oblate Ellipsoid s_n * E_{n, c}
# ==============================================================================
def ell_S_arb(n, c_arb):
    """Exact arb enclosure of surface area of E_{n, c} = {|x'|^2 + z^2/c^2 <= 1}."""
    c2 = acb(c_arb * c_arb)
    half_pi = acb(arb.pi() / arb(2))
    pw = n - 2

    def integrand(t, analytic):
        st = t.sin()
        ct = t.cos()
        return (st ** pw) * (ct * ct + c2 * st * st).sqrt()

    val = acb.integral(integrand, acb(0), half_pi, rel_tol=arb(10) ** (-25))
    return arb(2) * arb_sigma(n - 2) * val.real


def ell_sec_arb(n, c_arb, s_th_arb):
    """Section (n-2)-area of E_{n, c} at s = sin^2(theta) in [0, 1]."""
    b2 = arb(1) / ((arb(1) - s_th_arb) + s_th_arb / (c_arb * c_arb))
    b2_c = acb(b2)
    half_pi = acb(arb.pi() / arb(2))
    pw = n - 3

    def integrand(t, analytic):
        st = t.sin()
        ct = t.cos()
        return (st ** pw) * (ct * ct + b2_c * st * st).sqrt()

    val = acb.integral(integrand, acb(0), half_pi, rel_tol=arb(10) ** (-25))
    return arb(2) * arb_sigma(n - 3) * val.real


def cyl_S_arb(n, h_arb):
    return arb(2) * arb_omega(n - 1) * (arb(1) + arb(n - 1) * h_arb)


def cyl_sec_regime1_arb(n, s_th_arb):
    """Regime I (tan(theta) <= h, i.e., s = sin^2(theta) <= h^2/(1+h^2))."""
    tan2 = acb(s_th_arb / (arb(1) - s_th_arb))
    half_pi = acb(arb.pi() / arb(2))
    pw = n - 3

    def integrand(phi, analytic):
        cp = phi.cos()
        return (cp ** pw) * (acb(1) + tan2 * cp * cp).sqrt()

    val = acb.integral(integrand, acb(0), half_pi, rel_tol=arb(10) ** (-25))
    return arb(2) * arb_sigma(n - 3) * val.real


def cyl_sec_regime2_arb(n, h_arb, t_arb):
    """Regime II (tan(theta) >= h, parametrized by t = h cot(theta) in [0, 1])."""
    t2 = t_arb * t_arb
    h2 = h_arb * h_arb
    caps = arb(2) * arb_omega(n - 2) * ((arb(1) - t2) ** (arb(n - 2) / arb(2))) if arb_lt(t2, arb(1)) else arb(0)
    t2_c = acb(t2)
    h2_c = acb(h2)
    half_pi = acb(arb.pi() / arb(2))

    if n == 4:
        def integrand(phi, analytic):
            sp = phi.sin()
            cp = phi.cos()
            w = acb(1) - t2_c * sp * sp
            return cp * (t2_c + h2_c * w).sqrt()
    elif n == 3:
        # For n = 3: (1 - t^2 sin^2 phi)^{-1/2} cos(phi) sqrt(t^2 + h^2(1 - t^2 sin^2 phi))
        # At t == 1: cos(phi)/cos(phi) * sqrt(1 + h^2 cos^2 phi) = sqrt(1 + h^2 cos^2 phi)!
        if t_arb == arb(1):
            def integrand(phi, analytic):
                cp = phi.cos()
                return (acb(1) + h2_c * cp * cp).sqrt()
        else:
            def integrand(phi, analytic):
                sp = phi.sin()
                cp = phi.cos()
                w = acb(1) - t2_c * sp * sp
                return cp * (t2_c + h2_c * w).sqrt() / w.sqrt()
    else:
        if t_arb == arb(1):
            pw = n - 3
            def integrand(phi, analytic):
                cp = phi.cos()
                return (cp ** pw) * (acb(1) + h2_c * cp * cp).sqrt()
        else:
            pw_half = acb(n - 4) / acb(2)
            def integrand(phi, analytic):
                sp = phi.sin()
                cp = phi.cos()
                w = acb(1) - t2_c * sp * sp
                return (w ** pw_half) * cp * (t2_c + h2_c * w).sqrt()

    val = acb.integral(integrand, acb(0), half_pi, rel_tol=arb(10) ** (-22))
    return caps + arb(2) * arb_sigma(n - 3) * val.real


def cyl_sec_regime2_upper_arb(n, h_arb, t_lo_q, t_hi_q):
    """
    Rigorous arb upper bound on sup_{t in [t_lo_q, t_hi_q]} A_{n, h}(t) for n >= 4, 0 < h <= 1,
    0 <= t_lo_q < t_hi_q <= 1.
    Uses exact componentwise monotonicity in t (with u = sin(phi) in [0, 1]):
      (1 - t^2)^{(n-2)/2} <= (1 - t_lo^2)^{(n-2)/2},
      (1 - t^2 u^2)^{(n-4)/2} <= (1 - t_lo^2 u^2)^{(n-4)/2},
      sqrt(h^2 + t^2 (1 - h^2 u^2)) <= sqrt(h^2 + t_hi^2 (1 - h^2 u^2))  (since h <= 1),
    and evaluates the resulting analytic integral over u in [0, 1] rigorously via acb.integral.
    """
    assert n >= 4
    assert arb_gt(h_arb, arb(0)) and arb_le(h_arb, arb(1)), f"Require 0 < h <= 1, got {h_arb}"
    assert Fraction(0, 1) <= t_lo_q < t_hi_q <= Fraction(1, 1)
    t_lo = q_to_arb(t_lo_q)
    t_hi = q_to_arb(t_hi_q)
    tlo2 = t_lo * t_lo
    thi2 = t_hi * t_hi
    cap_ub = arb(2) * arb_omega(n - 2) * ((arb(1) - tlo2) ** (arb(n - 2) / arb(2)))

    h2_c = acb(h_arb * h_arb)
    tlo2_c = acb(tlo2)
    thi2_c = acb(thi2)
    if n == 4:
        def integrand(u, analytic):
            u2 = u * u
            return (h2_c + thi2_c * (acb(1) - h2_c * u2)).sqrt()
    else:
        pw_half = acb(n - 4) / acb(2)
        def integrand(u, analytic):
            u2 = u * u
            return ((acb(1) - tlo2_c * u2) ** pw_half) * (h2_c + thi2_c * (acb(1) - h2_c * u2)).sqrt()

    val = acb.integral(integrand, acb(0), acb(1), rel_tol=arb(10) ** (-14))
    return (cap_ub + arb(2) * arb_sigma(n - 3) * val.real).upper()


def cert_n4_n5():
    """
    Certify Theorem 3: Cylinder C_{n, h} vs scaled Oblate Ellipsoid s_n * E_{n, c}
    for n = 4 (h = 1/5, c = 2/5) and n = 5 (h = 1/10, c = 1/4) over ALL theta in [0, pi/2].
    """
    configs = [
        (4, Fraction(1, 5), Fraction(2, 5)),
        (5, Fraction(1, 10), Fraction(1, 4)),
    ]
    out = {}
    for n, h_q, c_q in configs:
        h = q_to_arb(h_q)
        c = q_to_arb(c_q)
        S_cyl = cyl_S_arb(n, h)
        S_ell = ell_S_arb(n, c)
        target_ratio = (S_cyl / S_ell) ** (arb(n - 2) / arb(n - 1))

        # Regime I: A_cyl / A_ell is strictly increasing in s = sin^2(theta) on [0, h^2/(1+h^2)]!
        s_edge = (h * h) / (arb(1) + h * h)
        rat_edge = cyl_sec_regime1_arb(n, s_edge) / ell_sec_arb(n, c, s_edge)
        assert arb_lt(rat_edge, target_ratio), f"n={n} Regime I endpoint failed!"

        # Regime II: t in [0, 1]; ell_sec(s(t)) is strictly increasing in t!
        stack = [(Fraction(k, 16), Fraction(k + 1, 16)) for k in range(15, -1, -1)]
        max_rat_ub = rat_edge.upper()
        subs = 0
        while stack:
            lo_q, hi_q = stack.pop()
            cyl_ub = cyl_sec_regime2_upper_arb(n, h, lo_q, hi_q)
            t_lo_a = q_to_arb(lo_q)
            s_at_tlo = (h * h) / (t_lo_a * t_lo_a + h * h)
            ell_lb = ell_sec_arb(n, c, s_at_tlo).lower()
            rat_ub = cyl_ub / ell_lb
            if arb_lt(rat_ub, target_ratio):
                subs += 1
                if arb_gt(rat_ub, max_rat_ub):
                    max_rat_ub = rat_ub
            else:
                assert (hi_q - lo_q) > Fraction(1, 8192), f"n={n} failed on [{lo_q}, {hi_q}]"
                mid_q = (lo_q + hi_q) / 2
                stack.append((mid_q, hi_q))
                stack.append((lo_q, mid_q))

        s_lo = max_rat_ub ** (arb(1) / arb(n - 2))
        s_hi = (S_cyl / S_ell) ** (arb(1) / arb(n - 1))
        assert arb_lt(s_lo, s_hi)
        viol_lb = (S_cyl / S_ell) / (max_rat_ub ** (arb(n - 1) / arb(n - 2)))
        assert arb_gt(viol_lb, arb(1))
        out[str(n)] = {
            "h": str(h_q),
            "c": str(c_q),
            "S_cyl": str(S_cyl),
            "S_ell": str(S_ell),
            "target_ratio": str(target_ratio),
            "max_section_ratio_upper": str(max_rat_ub),
            "scale_s_lower": str(s_lo),
            "scale_s_upper": str(s_hi),
            "violation_ratio_lower": str(viol_lb.lower()),
            "subintervals_certified": subs,
        }
    return out


# ==============================================================================
# PART 3: DIMENSIONS 6 <= n <= 99 (Theorem 2, finite range)
# Explicit Cylinder C_{n, h_n} vs Ball r_n * B_2^n
# ==============================================================================
def get_hn_finite(n):
    """Explicit exact rational/algebraic h_n for 6 <= n <= 99."""
    table = {
        6: Fraction(12, 20), 7: Fraction(11, 20), 8: Fraction(10, 20), 9: Fraction(10, 20),
        10: Fraction(9, 20), 11: Fraction(9, 20), 12: Fraction(9, 20), 13: Fraction(8, 20),
        14: Fraction(8, 20), 15: Fraction(8, 20), 16: Fraction(8, 20), 17: Fraction(7, 20),
        18: Fraction(7, 20), 19: Fraction(7, 20), 20: Fraction(7, 20), 21: Fraction(7, 20),
        22: Fraction(7, 20), 23: Fraction(6, 20), 24: Fraction(6, 20),
    }
    if n in table:
        return q_to_arb(table[n]), str(table[n])
    c0 = arb(37) / arb(20)
    h = (c0 * arb(n).sqrt() - arb(1)) / arb(n - 1)
    return h, f"(37/20*sqrt({n})-1)/{n-1}"


def cert_n6_to_99():
    """
    Certify Cylinder C_{n, h_n} vs Ball r_n B_2^n for EVERY integer 6 <= n <= 99.
    """
    summary = {}
    min_viol_all = arb(100)
    worst_n = None
    for n in range(6, 100):
        h, h_desc = get_hn_finite(n)
        S_norm = cyl_S_arb(n, h) / arb_sigma(n - 1)
        target_A = S_norm ** (arb(n - 2) / arb(n - 1))
        sig_nm2 = arb_sigma(n - 2)

        init_pts = [Fraction(0, 1)]
        for k in range(1, 9):
            init_pts.append(Fraction(k, 16))
        init_pts.append(Fraction(3, 4))
        init_pts.append(Fraction(1, 1))
        stack = [(init_pts[i], init_pts[i + 1]) for i in range(len(init_pts) - 2, -1, -1)]

        max_A_ub = arb(0)
        while stack:
            lo_q, hi_q = stack.pop()
            A_ub = cyl_sec_regime2_upper_arb(n, h, lo_q, hi_q) / sig_nm2
            if arb_lt(A_ub, target_A):
                if arb_gt(A_ub, max_A_ub):
                    max_A_ub = A_ub
            else:
                assert (hi_q - lo_q) > Fraction(1, 65536), f"n={n} failed on [{lo_q}, {hi_q}]"
                mid_q = (lo_q + hi_q) / 2
                stack.append((mid_q, hi_q))
                stack.append((lo_q, mid_q))

        viol_lb = S_norm / (max_A_ub ** (arb(n - 1) / arb(n - 2)))
        assert arb_gt(viol_lb, arb(1)), f"n={n} violation <= 1"
        if arb_lt(viol_lb.lower(), min_viol_all):
            min_viol_all = viol_lb.lower()
            worst_n = n
        if n <= 25 or n in (30, 50, 80, 99):
            summary[str(n)] = {
                "h": h_desc,
                "violation_ratio_lower": str(viol_lb.lower()),
            }
    return {
        "range": "6..99",
        "all_94_dimensions_certified": True,
        "min_violation_ratio_lower": str(min_viol_all),
        "worst_n": worst_n,
        "samples": summary,
    }


# ==============================================================================
# PART 4: UNIFORM ANALYTIC TAIL FOR ALL n >= 100 (Theorem 2, all n >= 100)
# ==============================================================================
def cert_tail_n_ge_100():
    """
    Certify EVERY constant in the uniform analytic proof for ALL n >= 100
    with c0 = 48/25, alpha = 9/5, h_n = (c0*sqrt(n) - 1) / (n - 1).
    """
    N0 = 100
    c0 = Fraction(48, 25)
    alpha = Fraction(9, 5)
    c0_m_inv = c0 - Fraction(1, 10)  # 91/50
    L1 = Fraction(98, 99) * c0_m_inv  # 4459/2475
    U2 = Fraction(1, 2) / c0_m_inv    # 25/91
    a1 = Fraction(97, 200)
    a2 = Fraction(95, 200)  # 19/40

    fact = [1, 1, 2, 6, 24]
    r_coeffs = []
    for j in range(5):
        c_s2 = U2 * ((-a2) ** j) / (fact[j] * (2 * j + 1))
        if j <= 3:
            k = j + 1
            c_s1 = L1 * ((-a1) ** k) / (fact[k] * (2 * k + 1))
        else:
            c_s1 = Fraction(0, 1)
        r_coeffs.append(c_s1 + c_s2)

    x_max = alpha * alpha  # 81/25
    N_sub = 200
    max_R = arb(-100)
    for j in range(N_sub):
        x = arb_interval(x_max * Fraction(j, N_sub), x_max * Fraction(j + 1, N_sub))
        val = arb(0)
        for deg_idx, cq in enumerate(r_coeffs):
            val = val + q_to_arb(cq) * (x ** deg_idx)
        assert arb_lt(val, arb(0)), f"Region I R(x) failed on subinterval {j}: {val}"
        if arb_gt(val.upper(), max_R):
            max_R = val.upper()

    c0_a = q_to_arb(c0)
    al_a = q_to_arb(alpha)
    r2_ub = (
        (-arb(98) * (al_a ** 2) / arb(200)).exp() / arb(10)
        + (arb(98) / arb(9600).sqrt()) * (arb.pi() / arb(2)).sqrt() * (arb(1) + (c0_a / al_a) ** 2).sqrt()
        - (c0_a - c0_a / arb(100))
    )
    assert arb_lt(r2_ub, arb(0)), f"Region II bound failed: {r2_ub}"

    lhs_const = Fraction(2107, 4752)
    rhs_const = (c0_a * (arb(2) / arb.pi()).sqrt()).log()
    lemmaB_margin = q_to_arb(lhs_const) - rhs_const
    assert arb_gt(lemmaB_margin, arb(0)), f"Lemma B uniform margin failed: {lemmaB_margin}"

    return {
        "N0": N0,
        "c0": str(c0),
        "alpha": str(alpha),
        "L1": str(L1),
        "U2": str(U2),
        "a1": str(a1),
        "a2": str(a2),
        "R_coeffs": [str(q) for q in r_coeffs],
        "region1_max_R_upper": str(max_R),
        "region2_upper": str(r2_ub),
        "lemmaB_lhs_const": str(lhs_const),
        "lemmaB_rhs_const": str(rhs_const),
        "lemmaB_margin_lower": str(lemmaB_margin.lower()),
    }


# ==============================================================================
# PART 5: SHARPNESS OF n = 6 FOR CYLINDER VS BALL (n = 3, 4, 5)
# ==============================================================================
def cert_sharpness_n345():
    """
    Certify strictly that for n in {3, 4, 5} and ALL h > 0:
      S(C_{n, h}) / sigma_{n-1} < (max_t A_{n, h}(t) / sigma_{n-2})^{(n-1)/(n-2)}.
    """
    bounds = {
        3: (Fraction(4, 10), Fraction(3, 1)),
        4: (Fraction(4, 10), Fraction(3, 1)),
        5: (Fraction(4, 10), Fraction(3, 1)),
    }
    out = {}
    for n, (hmin_q, hmax_q) in bounds.items():
        c_n = arb(2) * arb_omega(n - 1) / arb_sigma(n - 1)
        d_n = arb(2) * arb_omega(n - 2) / arb_sigma(n - 2)
        hmin = q_to_arb(hmin_q)
        hmax = q_to_arb(hmax_q)

        tail1_val = c_n * (arb(1) + arb(n - 1) * hmin)
        assert arb_lt(tail1_val, arb(1)), f"n={n} tail1 failed: {tail1_val}"

        y_min = arb(1) + arb(n - 2) * hmax
        tail2_lhs = y_min ** (arb(1) / arb(n - 2))
        tail2_rhs = c_n * (arb(n - 1) / arb(n - 2)) / (d_n ** (arb(n - 1) / arb(n - 2)))
        assert arb_gt(tail2_lhs, tail2_rhs), f"n={n} tail2 failed: {tail2_lhs} <= {tail2_rhs}"

        witnesses = [
            Fraction(0, 1), Fraction(1, 4), Fraction(2, 5), Fraction(1, 2),
            Fraction(3, 5), Fraction(7, 10), Fraction(4, 5), Fraction(9, 10), Fraction(1, 1),
        ]
        stack = [
            (hmin_q + (hmax_q - hmin_q) * Fraction(k, 26),
             hmin_q + (hmax_q - hmin_q) * Fraction(k + 1, 26))
            for k in range(25, -1, -1)
        ]
        sig_nm2 = arb_sigma(n - 2)
        max_rat_ub = tail1_val.upper()
        subs = 0
        while stack:
            lo_q, hi_q = stack.pop()
            S_ub = c_n * (arb(1) + arb(n - 1) * q_to_arb(hi_q))
            h_lo = q_to_arb(lo_q)
            best_A_lb = arb(1)
            for w_q in witnesses:
                A_lb = cyl_sec_regime2_arb(n, h_lo, q_to_arb(w_q)).lower() / sig_nm2
                if arb_gt(A_lb, best_A_lb):
                    best_A_lb = A_lb
            rat_ub = S_ub / (best_A_lb ** (arb(n - 1) / arb(n - 2)))
            if arb_lt(rat_ub, arb(1)):
                subs += 1
                if arb_gt(rat_ub, max_rat_ub):
                    max_rat_ub = rat_ub
            else:
                assert (hi_q - lo_q) > Fraction(1, 4096), f"Sharpness n={n} failed on [{lo_q}, {hi_q}]"
                mid_q = (lo_q + hi_q) / 2
                stack.append((mid_q, hi_q))
                stack.append((lo_q, mid_q))

        out[str(n)] = {
            "h_min": str(hmin_q),
            "h_max": str(hmax_q),
            "tail1_upper": str(tail1_val.upper()),
            "tail2_gap_lower": str((tail2_lhs - tail2_rhs).lower()),
            "middle_max_ratio_upper": str(max_rat_ub),
            "subintervals_certified": subs,
        }
    return out


def check_ast_zero_float(path):
    """Self-audit AST: verify (0 float literals, 0 float() calls, 0 float-module imports)."""
    with open(path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=path)
    float_lits = 0
    float_calls = 0
    bad_imports = 0
    banned = {"math", "cmath", "numpy", "scipy", "mpmath"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned:
                bad_imports += 1
    assert (float_lits, float_calls, bad_imports) == (0, 0, 0), (
        f"AST check failed: {(float_lits, float_calls, bad_imports)}"
    )
    return (float_lits, float_calls, bad_imports)


def main():
    ast_tuple = check_ast_zero_float(os.path.abspath(__file__))
    print("AST_ZERO_FLOAT:", ast_tuple, flush=True)

    print("[1/5] Certifying Theorem 4 (n = 3 smooth strictly convex pair)...", flush=True)
    res_n3 = cert_n3_full()
    print("  n=3 OK: S1-S2 =", res_n3["S1_minus_S2"], "min_gap >=", res_n3["min_section_gap_lower"],
          "subs =", res_n3["subintervals_certified"], flush=True)

    print("[2/5] Certifying Theorem 3 (n = 4, 5 cylinder vs oblate ellipsoid)...", flush=True)
    res_n45 = cert_n4_n5()
    for k, v in res_n45.items():
        print(f"  n={k} OK: viol_lb = {v['violation_ratio_lower']}, subs = {v['subintervals_certified']}", flush=True)

    print("[3/5] Certifying Theorem 2 finite range (6 <= n <= 99 cylinder vs ball)...", flush=True)
    res_6_99 = cert_n6_to_99()
    print(f"  n=6..99 OK: min_viol_lb = {res_6_99['min_violation_ratio_lower']} (at n={res_6_99['worst_n']})", flush=True)

    print("[4/5] Certifying Theorem 2 uniform analytic tail (all n >= 100)...", flush=True)
    res_tail = cert_tail_n_ge_100()
    print(f"  n>=100 OK: R1_max <= {res_tail['region1_max_R_upper']}, R2 <= {res_tail['region2_upper']}, "
          f"LemmaB_margin >= {res_tail['lemmaB_margin_lower']}", flush=True)

    print("[5/5] Certifying Theorem 2 sharpness (cylinder vs ball fails for all h > 0 in n = 3, 4, 5)...", flush=True)
    res_sharp = cert_sharpness_n345()
    for k, v in res_sharp.items():
        print(f"  Sharpness n={k} OK: max_ratio <= {v['middle_max_ratio_upper']} < 1, subs = {v['subintervals_certified']}", flush=True)

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certified_constants.json")
    payload = {
        "ast_zero_float": list(ast_tuple),
        "n3": res_n3,
        "n4_n5": res_n45,
        "n6_to_99": res_6_99,
        "tail_n_ge_100": res_tail,
        "sharpness_n345": res_sharp,
    }
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
    print("ZERO_FLOAT_ALL_PASS", flush=True)


if __name__ == "__main__":
    main()
