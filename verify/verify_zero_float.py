"""
Zero-float, pure-real rigorous verification suite for:
  "Complete Negative Resolution of the Busemann-Petty Problem for Surface Area
   in All Dimensions n >= 3"
Author: Lluis Eriksson

Uses ONLY exact rational arithmetic (fractions.Fraction) and pure-real
arbitrary-precision ball arithmetic (flint.arb).
Zero floating-point literals, zero float() calls, zero float-module imports,
zero complex arithmetic (no flint.acb, no acb.integral, zero branch-cut risk).
Every integral is certified either by:
  (i) an exact one-line monotone left/right Riemann sum on a monotone integrand, or
  (ii) the elementary composite midpoint rule with rigorous real-interval second-
       derivative remainder (Jet2Arb): int_a^b f(x) dx in h*f(m) + (h^3/24)*f''([a,b]).
"""

from fractions import Fraction
import ast
import json
import os

from flint import arb, ctx

ctx.dps = 35


def q_to_arb(q):
    return arb(q.numerator) / arb(q.denominator)


def arb_interval(lo, hi):
    """Create a real arb ball enclosing [lo, hi] where lo, hi are arb/int/Fraction."""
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
    """Exact real arb enclosure of volume omega_k = pi^{k/2} / Gamma(k/2 + 1)."""
    half_k = arb(k) / arb(2)
    return (arb.pi() ** half_k) / (half_k + arb(1)).gamma()


def arb_sigma(k):
    """Exact real arb enclosure of surface area sigma_k = (k+1) * omega_{k+1} of S^k."""
    return arb(k + 1) * arb_omega(k + 1)


def arb_pow_nat_exact(x, k):
    """Exact wrapping-free k-th power of a real arb interval x for integer k >= 0."""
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


# ==============================================================================
# Real Dual numbers (DualArb: f, f') and 2nd-order Taylor Jets (Jet2Arb: f, f', f'')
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


def dual_pow_nat(a, k):
    """Exact wrapping-free k-th power of a DualArb for integer k >= 1."""
    return DualArb(arb_pow_nat_exact(a.v, k), arb(k) * arb_pow_nat_exact(a.v, k - 1) * a.d)


class Jet2Arb:
    """Exact 2nd-order real Taylor jet (v, d1, d2) = (f, f', f'') over flint.arb."""
    __slots__ = ("v", "d1", "d2")

    def __init__(self, v, d1=None, d2=None):
        self.v = v if isinstance(v, arb) else arb(v)
        self.d1 = arb(0) if d1 is None else (d1 if isinstance(d1, arb) else arb(d1))
        self.d2 = arb(0) if d2 is None else (d2 if isinstance(d2, arb) else arb(d2))

    def __add__(self, o):
        if not isinstance(o, Jet2Arb):
            o = Jet2Arb(o)
        return Jet2Arb(self.v + o.v, self.d1 + o.d1, self.d2 + o.d2)

    def __radd__(self, o):
        return self.__add__(o)

    def __sub__(self, o):
        if not isinstance(o, Jet2Arb):
            o = Jet2Arb(o)
        return Jet2Arb(self.v - o.v, self.d1 - o.d1, self.d2 - o.d2)

    def __rsub__(self, o):
        o = Jet2Arb(o)
        return Jet2Arb(o.v - self.v, o.d1 - self.d1, o.d2 - self.d2)

    def __mul__(self, o):
        if not isinstance(o, Jet2Arb):
            o = Jet2Arb(o)
        return Jet2Arb(
            self.v * o.v,
            self.d1 * o.v + self.v * o.d1,
            self.d2 * o.v + arb(2) * self.d1 * o.d1 + self.v * o.d2,
        )

    def __rmul__(self, o):
        return self.__mul__(o)

    def __truediv__(self, o):
        if not isinstance(o, Jet2Arb):
            o = Jet2Arb(o)
        q = self.v / o.v
        q1 = (self.d1 - q * o.d1) / o.v
        q2 = (self.d2 - arb(2) * q1 * o.d1 - q * o.d2) / o.v
        return Jet2Arb(q, q1, q2)

    def __neg__(self):
        return Jet2Arb(-self.v, -self.d1, -self.d2)

    def pow_rat(self, num, den):
        p = arb(num) / arb(den)
        pm1 = p - arb(1)
        pm2 = p - arb(2)
        ap1 = self.v ** pm1
        ap2 = self.v ** pm2
        return Jet2Arb(
            self.v ** p,
            p * ap1 * self.d1,
            p * pm1 * ap2 * (self.d1 * self.d1) + p * ap1 * self.d2,
        )

    def sqrt(self):
        s = self.v.sqrt()
        s1 = self.d1 / (arb(2) * s)
        s2 = (self.d2 - arb(2) * s1 * s1) / (arb(2) * s)
        return Jet2Arb(s, s1, s2)

    def sin(self):
        s = self.v.sin()
        c = self.v.cos()
        return Jet2Arb(s, c * self.d1, c * self.d2 - s * (self.d1 * self.d1))

    def cos(self):
        c = self.v.cos()
        s = self.v.sin()
        return Jet2Arb(c, -s * self.d1, -s * self.d2 - c * (self.d1 * self.d1))


def jet_pow_nat(a, k):
    """Exact wrapping-free k-th power of a Jet2Arb for integer k >= 1."""
    vk = arb_pow_nat_exact(a.v, k)
    vkm1 = arb_pow_nat_exact(a.v, k - 1)
    d1 = arb(k) * vkm1 * a.d1
    if k == 1:
        d2 = a.d2
    else:
        vkm2 = arb_pow_nat_exact(a.v, k - 2)
        d2 = arb(k * (k - 1)) * vkm2 * (a.d1 * a.d1) + arb(k) * vkm1 * a.d2
    return Jet2Arb(vk, d1, d2)


def arb_midpoint_integral(func_jet, a_arb, b_arb, M):
    """
    Rigorous pure-real composite midpoint quadrature over [a_arb, b_arb] using M uniform panels:
      int_{x_k}^{x_{k+1}} f(x) dx = h * f(m_k) + (h^3 / 24) * f''(xi_k)
                                  in h * f(m_k) + (h^3 / 24) * f''([x_k, x_{k+1}]).
    Zero complex arithmetic, zero branch cuts.
    """
    L = b_arb - a_arb
    h = L / arb(M)
    h3_over_24 = (h * h * h) / arb(24)
    total = arb(0)
    for k in range(M):
        x_lo = a_arb + L * arb(k) / arb(M)
        x_hi = a_arb + L * arb(k + 1) / arb(M)
        m_k = a_arb + L * (arb(2 * k + 1) / arb(2 * M))
        val_mid = func_jet(Jet2Arb(m_k, arb(1), arb(0))).v
        box_jet = func_jet(Jet2Arb(x_lo.union(x_hi), arb(1), arb(0)))
        assert box_jet.d2.is_finite(), f"Non-finite f'' on panel {k}/{M}"
        total = total + h * val_mid + h3_over_24 * box_jet.d2
    return total


# ==============================================================================
# PART 1: DIMENSION n = 3 (Theorem 4)
# Explicit C^omega strictly convex bodies of revolution K_1, K_2 in R^3
# ==============================================================================
N3_C_RATS = (
    Fraction(-70602, 10000000),
    Fraction(-89150, 10000000),
    Fraction(-14896, 10000000),
    Fraction(2082, 10000000),
    Fraction(-3112, 10000000),
)


def cheb_T_and_dT(m, x):
    """Return (T_m(x), T_m'(x)) for m in 0..4, works on arb, DualArb, Jet2Arb."""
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


def G_and_dG_du_generic(u_obj, use_c, pow_nat_fn, one_obj):
    """Evaluate (G(u), G'(u)) for DualArb or Jet2Arb using wrapping-free natural powers."""
    one_m_u = one_obj - u_obj
    u3 = pow_nat_fn(u_obj, 3)
    u4 = pow_nat_fn(u_obj, 4)
    om3 = pow_nat_fn(one_m_u, 3)
    om4 = pow_nat_fn(one_m_u, 4)
    S = u4 * arb(6561) + om4
    dS = u3 * arb(26244) - om3 * arb(4)
    g_p = S.pow_rat(1, 8)
    dg_p = (S.pow_rat(-7, 8) * dS) * (arb(1) / arb(8))
    E = one_obj + u_obj * arb(8)
    sqE = E.sqrt()
    g = g_p + sqE * (arb(1) / arb(10))
    dg = dg_p + (one_obj / sqE) * (arb(4) / arb(10))
    if use_c:
        x = u_obj * arb(2) - one_obj
        for m, q in enumerate(N3_C_RATS):
            cm = q_to_arb(q)
            Tm, dTm = cheb_T_and_dT(m, x)
            g = g + Tm * cm
            dg = dg + dTm * (cm * arb(2))
    return g, dg


def deltaG_and_dG_du_generic(u_obj, one_obj, zero_obj):
    """Evaluate (deltaG, deltaG') = (G_2 - G_1, G_2' - G_1') directly (zero cancellation)."""
    x = u_obj * arb(2) - one_obj
    dg_val = zero_obj
    dg_der = zero_obj
    for m, q in enumerate(N3_C_RATS):
        cm = q_to_arb(q)
        Tm, dTm = cheb_T_and_dT(m, x)
        dg_val = dg_val + Tm * cm
        dg_der = dg_der + dTm * (cm * arb(2))
    return dg_val, dg_der


def cert_n3_convexity():
    """Certify strictly that g_i(phi) > 0 and g_i''(phi) + g_i(phi) > 0 for ALL phi in [0, pi/2]."""
    N_sub = 200
    min_g1 = arb(100)
    min_g2 = arb(100)
    min_w1 = arb(100)
    min_w2 = arb(100)
    for j in range(N_sub):
        u = arb_interval(Fraction(j, N_sub), Fraction(j + 1, N_sub))
        om = arb(1) - u
        u3 = arb_pow_nat_exact(u, 3)
        u4 = arb_pow_nat_exact(u, 4)
        om3 = arb_pow_nat_exact(om, 3)
        om4 = arb_pow_nat_exact(om, 4)
        S = arb(6561) * u4 + om4
        E = arb(1) + arb(8) * u
        g1 = (S ** (arb(1) / arb(8))) + (arb(1) / arb(10)) * E.sqrt()
        wp = arb(7 * 6561) * u3 * om3 / (S ** (arb(15) / arb(8)))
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
        "N_sub": N_sub,
        "min_g1_lower": str(min_g1),
        "min_g2_lower": str(min_g2),
        "min_w1_lower": str(min_w1),
        "min_w2_lower": str(min_w2),
    }


def n3_surface_area_arb(use_c, M=256):
    """Pure-real arb composite midpoint enclosure of Area(dK_i) on [0, 1]."""
    one = Jet2Arb(1)

    def integrand(x_jet):
        u_jet = jet_pow_nat(x_jet, 2)
        G, dG = G_and_dG_du_generic(u_jet, use_c, jet_pow_nat, one)
        rad = G * G + arb(4) * u_jet * (one - u_jet) * (dG * dG)
        return rad.sqrt() / (G * G * G)

    return arb(4) * arb.pi() * arb_midpoint_integral(integrand, arb(0), arb(1), M)


def n3_surface_area_diff_arb(M=256):
    """
    Pure-real arb composite midpoint enclosure of Area(dK_1) - Area(dK_2) directly via
    the exact cancellation-free rationalization of h_1 - h_2 (zero catastrophic cancellation).
    """
    one = Jet2Arb(1)
    zero = Jet2Arb(0)

    def integrand(x_jet):
        u_jet = jet_pow_nat(x_jet, 2)
        G1, dG1 = G_and_dG_du_generic(u_jet, False, jet_pow_nat, one)
        delG, deldG = deltaG_and_dG_du_generic(u_jet, one, zero)
        G2 = G1 + delG
        dG2 = dG1 + deldG
        w4 = arb(4) * u_jet * (one - u_jet)
        G1_2 = G1 * G1
        G2_2 = G2 * G2
        G1_3 = G1_2 * G1
        G2_3 = G2_2 * G2
        Q1 = G1_2 + w4 * (dG1 * dG1)
        Q2 = G2_2 + w4 * (dG2 * dG2)
        sqQ1 = Q1.sqrt()
        sqQ2 = Q2.sqrt()
        # G2^6 Q1 - G1^6 Q2 = G1^2 G2^2 (G2^2 + G1^2)(G2 + G1) delG
        #   + w4 * ((G2^2 + G2 G1 + G1^2) delG dG1 - G1^3 deldG) * (G2^3 dG1 + G1^3 dG2)
        term_a = G1_2 * G2_2 * (G2_2 + G1_2) * (G2 + G1) * delG
        diff_q = (G2_2 + G2 * G1 + G1_2) * delG * dG1 - G1_3 * deldG
        sum_q = G2_3 * dG1 + G1_3 * dG2
        num = term_a + w4 * diff_q * sum_q
        den = G1_3 * G2_3 * (G2_3 * sqQ1 + G1_3 * sqQ2)
        return num / den

    return arb(4) * arb.pi() * arb_midpoint_integral(integrand, arb(0), arb(1), M)


def n3_section_diff_at_s(s_arb, M=64):
    """
    Pure-real arb composite midpoint enclosure of D(s) = Per_2(s) - Per_1(s)
    using the exact cancellation-free factorization (eq:cancel-free) in Jet2Arb.
    """
    one = Jet2Arb(1)
    zero = Jet2Arb(0)
    s_j = Jet2Arb(s_arb)
    s2_j = Jet2Arb(s_arb * s_arb)
    half_pi = arb.pi() / arb(2)

    def integrand(psi_jet):
        cp = psi_jet.cos()
        sp = psi_jet.sin()
        cp2 = cp * cp
        sp2 = sp * sp
        u_jet = s_j * cp2
        G1, dG1 = G_and_dG_du_generic(u_jet, False, jet_pow_nat, one)
        delG, deldG = deltaG_and_dG_du_generic(u_jet, one, zero)
        G2 = G1 + delG
        dG2 = dG1 + deldG
        w4 = arb(4) * cp2 * sp2
        G1_2 = G1 * G1
        G2_2 = G2 * G2
        R1 = G1_2 + s2_j * (dG1 * dG1) * w4
        R2 = G2_2 + s2_j * (dG2 * dG2) * w4
        sqR1 = R1.sqrt()
        sqR2 = R2.sqrt()
        sumG = G1 + G2
        term_a = -(G1_2 * G2_2 * sumG * delG)
        diff_q = G1_2 * deldG - sumG * delG * dG1
        sum_q = G1_2 * dG2 + G2_2 * dG1
        num = term_a + s2_j * diff_q * sum_q * w4
        den = G1_2 * G2_2 * (G1_2 * sqR2 + G2_2 * sqR1)
        return num / den

    return arb(4) * arb_midpoint_integral(integrand, arb(0), half_pi, M)


def n3_lipschitz_bound_on_S(s_box, n_psi=128):
    """
    Rigorous pure-real arb upper bound on sup_{s in s_box} |D'(s)|
    via DualArb interval Riemann sum of exact cancellation-free (eq:cancel-free).
    """
    half_pi = arb.pi() / arb(2)
    h_psi = half_pi / arb(n_psi)
    s_dual = DualArb(s_box, arb(1))
    s2_dual = s_dual * s_dual
    one = DualArb(1)
    zero = DualArb(0)
    total = arb(0)
    for k in range(n_psi):
        psi = arb_interval(half_pi * arb(k) / arb(n_psi), half_pi * arb(k + 1) / arb(n_psi))
        cp = psi.cos()
        sp = psi.sin()
        cp2 = cp * cp
        sp2 = sp * sp
        u_dual = s_dual * cp2
        G1, dG1 = G_and_dG_du_generic(u_dual, False, dual_pow_nat, one)
        delG, deldG = deltaG_and_dG_du_generic(u_dual, one, zero)
        G2 = G1 + delG
        dG2 = dG1 + deldG
        w4 = arb(4) * cp2 * sp2
        G1_2 = G1 * G1
        G2_2 = G2 * G2
        R1 = G1_2 + s2_dual * (dG1 * dG1) * w4
        R2 = G2_2 + s2_dual * (dG2 * dG2) * w4
        sqR1 = R1.sqrt()
        sqR2 = R2.sqrt()
        sumG = G1 + G2
        term_a = -(G1_2 * G2_2 * sumG * delG)
        diff_q = G1_2 * deldG - sumG * delG * dG1
        sum_q = G1_2 * dG2 + G2_2 * dG1
        num = term_a + s2_dual * diff_q * sum_q * w4
        den = G1_2 * G2_2 * (G1_2 * sqR2 + G2_2 * sqR1)
        diff_f = num / den
        total = total + diff_f.d * h_psi
    return arb(4) * arb_abs_upper(total)


def cert_n3_full():
    """Complete pure-real arb certification of Theorem 4 (n = 3) over ALL s in [0, 1]."""
    conv_info = cert_n3_convexity()
    S1 = n3_surface_area_arb(False, M=512)
    S2 = n3_surface_area_arb(True, M=512)
    diff_S = n3_surface_area_diff_arb(M=4096)
    assert arb_gt(diff_S, arb(0)), f"n=3 surface area failed: diff_S={diff_S}"
    # Cross-check direct diff against S1 - S2 enclosure overlap
    assert (S1 - S2).overlaps(diff_S), "Direct diff_S does not overlap S1 - S2!"

    # Sample key grid points of D(s) for transparent manuscript appendix table
    sample_s = [Fraction(k, 10) for k in range(11)] + [Fraction(1, 16), Fraction(8, 100)]
    samples = {}
    for sq in sorted(set(sample_s)):
        samples[str(sq)] = str(n3_section_diff_at_s(q_to_arb(sq), M=1024))

    stack = [(Fraction(k, 16), Fraction(k + 1, 16), None) for k in range(15, -1, -1)]
    min_certified_gap = arb(100)
    subintervals_checked = 0
    min_width = Fraction(1, 1)
    while stack:
        lo_q, hi_q, parent_L = stack.pop()
        mid_q = (lo_q + hi_q) / 2
        half_w = q_to_arb((hi_q - lo_q) / 2)
        M_per_use = 64 if (hi_q - lo_q) >= Fraction(1, 64) else 256
        D_mid = n3_section_diff_at_s(q_to_arb(mid_q), M=M_per_use)
        if not arb_gt(D_mid, arb(0)):
            D_mid = n3_section_diff_at_s(q_to_arb(mid_q), M=256)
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
            if (hi_q - lo_q) < min_width:
                min_width = hi_q - lo_q
            if arb_lt(lb.lower(), min_certified_gap):
                min_certified_gap = lb.lower()
        else:
            assert (hi_q - lo_q) > Fraction(1, 100000), f"n=3 failed to certify on [{lo_q}, {hi_q}]"
            stack.append((mid_q, hi_q, L_ub))
            stack.append((lo_q, mid_q, L_ub))

    return {
        "quadrature_method": "pure_real_arb_midpoint_Jet2Arb",
        "M_area": 4096,
        "M_per": "64/256",
        "convexity": conv_info,
        "S1": str(S1),
        "S2": str(S2),
        "S1_minus_S2": str(diff_S),
        "min_section_gap_lower": str(min_certified_gap),
        "subintervals_certified": subintervals_checked,
        "min_subinterval_width": str(min_width),
        "D_samples": samples,
    }


# ==============================================================================
# PART 2: DIMENSIONS n = 4 and n = 5 (Theorem 3)
# Pure-real arb: monotone left Riemann sum for cylinder, Jet2Arb midpoint for ellipsoid
# ==============================================================================
def ell_S_arb(n, c_arb, M=128):
    """Pure-real arb composite midpoint enclosure of Vol_{n-1}(dE_{n, c})."""
    c2 = c_arb * c_arb
    half_pi = arb.pi() / arb(2)
    pw = n - 2

    def integrand(t_jet):
        st = t_jet.sin()
        ct = t_jet.cos()
        rad = (ct * ct + st * st * c2).sqrt()
        return jet_pow_nat(st, pw) * rad

    return arb(2) * arb_sigma(n - 2) * arb_midpoint_integral(integrand, arb(0), half_pi, M)


def ell_sec_arb(n, c_arb, s_th_arb, M=128):
    """Pure-real arb composite midpoint enclosure of Vol_{n-2}(dE_{n, c} cap u_theta^perp)."""
    b2 = arb(1) / ((arb(1) - s_th_arb) + s_th_arb / (c_arb * c_arb))
    half_pi = arb.pi() / arb(2)
    pw = n - 3

    def integrand(t_jet):
        st = t_jet.sin()
        ct = t_jet.cos()
        rad = (ct * ct + st * st * b2).sqrt()
        if pw == 0:
            return rad
        return jet_pow_nat(st, pw) * rad

    return arb(2) * arb_sigma(n - 3) * arb_midpoint_integral(integrand, arb(0), half_pi, M)


def cyl_S_arb(n, h_arb):
    return arb(2) * arb_omega(n - 1) * (arb(1) + arb(n - 1) * h_arb)


def cyl_sec_regime1_upper_arb(n, s_th_arb, M=512):
    """
    Pure-real arb upper bound on Regime I A_{n, h}(theta):
      2 * sigma_{n-3} * int_0^{pi/2} cos^{n-3}(phi) * sqrt(1 + tan^2(theta) cos^2(phi)) dphi.
    Integrand is strictly decreasing on [0, pi/2] for all n >= 3, so the left Riemann sum
    with M uniform panels is an exact one-line upper bound (zero derivatives, zero acb).
    """
    assert n >= 3
    tan2 = s_th_arb / (arb(1) - s_th_arb)
    half_pi = arb.pi() / arb(2)
    h_phi = half_pi / arb(M)
    pw = n - 3
    total = arb(0)
    for j in range(M):
        phi = half_pi * arb(j) / arb(M)
        cp = phi.cos()
        val = (cp ** pw) * (arb(1) + tan2 * cp * cp).sqrt() if pw > 0 else (arb(1) + tan2 * cp * cp).sqrt()
        total = total + val
    return (arb(2) * arb_sigma(n - 3) * h_phi * total).upper()


def cyl_sec_regime2_upper_arb(n, h_arb, t_lo_q, t_hi_q, M=256):
    """
    Rigorous pure-real arb upper bound on sup_{t in [t_lo_q, t_hi_q]} A_{n, h}(t)
    for n >= 4, 0 < h <= 1, 0 <= t_lo_q <= t_hi_q <= 1.
    By componentwise monotonicity in t (eq:reg2-mono):
      A_{n, h}(t) <= 2*omega_{n-2}*(1 - t_lo^2)^{(n-2)/2}
                   + 2*sigma_{n-3} * int_0^1 I(u) du,
    where I(u) = (1 - t_lo^2 u^2)^{(n-4)/2} * sqrt(h^2 + t_hi^2 (1 - h^2 u^2))
    is strictly non-increasing in u on [0, 1] for all n >= 4 and 0 < h <= 1.
    Hence the left Riemann sum (1/M) * sum_{j=0}^{M-1} I(j/M) is an exact one-line
    pure-real upper bound (zero derivatives, zero complex numbers, zero branch cuts).
    """
    assert n >= 4
    assert arb_gt(h_arb, arb(0)) and arb_le(h_arb, arb(1)), f"Require 0 < h <= 1, got {h_arb}"
    assert Fraction(0, 1) <= t_lo_q <= t_hi_q <= Fraction(1, 1)
    t_lo = q_to_arb(t_lo_q)
    t_hi = q_to_arb(t_hi_q)
    tlo2 = t_lo * t_lo
    thi2 = t_hi * t_hi
    h2 = h_arb * h_arb
    cap_ub = arb(2) * arb_omega(n - 2) * ((arb(1) - tlo2) ** (arb(n - 2) / arb(2))) if t_lo_q < 1 else arb(0)

    pw_half = arb(n - 4) / arb(2)
    total = arb(0)
    for j in range(M):
        u = arb(j) / arb(M)
        u2 = u * u
        rad = (h2 + thi2 * (arb(1) - h2 * u2)).sqrt()
        if n == 4:
            total = total + rad
        else:
            total = total + ((arb(1) - tlo2 * u2) ** pw_half) * rad
    lat_ub = arb(2) * arb_sigma(n - 3) * (total / arb(M))
    return (cap_ub + lat_ub).upper()


def cyl_sec_witness_lower_arb(n, h_arb, t_q, M=256):
    """
    Rigorous pure-real arb lower bound on A_{n, h}(t_q) for n in {3, 4, 5}, h > 0, t_q in [0, 1].
    Uses exact one-line monotone Riemann sums (zero derivatives, zero complex numbers, zero singularities):
      - For n in {4, 5}: I(u) = (1 - t^2 u^2)^{(n-4)/2} * sqrt(t^2 + h^2(1 - t^2 u^2)) is
        non-increasing on [0, 1] -> right Riemann sum (1/M) * sum_{j=1}^M I(j/M) is an exact LB!
        (Wait: when h > 1, t^2 + h^2(1 - t^2 u^2) = h^2 + t^2(1 - h^2 u^2) is STILL strictly
         decreasing in u since -h^2 t^2 u^2 decreases in u for ALL h > 0!!)
      - For n = 3 and t_q < 1: I(u) = sqrt(h^2 + t^2 / (1 - t^2 u^2)) is non-decreasing on [0, 1)
        -> left Riemann sum (1/M) * sum_{j=0}^{M-1} I(j/M) is an exact LB (never evaluates u = 1)!
      - For n = 3 and t_q == 1: Regime I formula 4 * int_0^{pi/2} sqrt(1 + h^2 cos^2 phi) dphi has
        strictly decreasing integrand on [0, pi/2] -> right Riemann sum is an exact LB (zero singularity)!
    """
    assert n in (3, 4, 5)
    h2 = h_arb * h_arb
    t = q_to_arb(t_q)
    t2 = t * t
    if t_q == Fraction(0, 1):
        return (arb(2) * arb_omega(n - 2) * (arb(1) + arb(n - 2) * h_arb)).lower()
    if n == 3 and t_q == Fraction(1, 1):
        half_pi = arb.pi() / arb(2)
        h_phi = half_pi / arb(M)
        total = arb(0)
        for j in range(1, M + 1):
            phi = half_pi * arb(j) / arb(M)
            cp = phi.cos()
            total = total + (arb(1) + h2 * cp * cp).sqrt()
        return (arb(4) * h_phi * total).lower()
    if n == 3:
        cap_lb = arb(4) * (arb(1) - t2).sqrt()
        total = arb(0)
        for j in range(M):
            u = arb(j) / arb(M)
            total = total + (h2 + t2 / (arb(1) - t2 * u * u)).sqrt()
        return (cap_lb + arb(4) * (total / arb(M))).lower()
    # n in {4, 5}: both (1 - t^2 u^2)^{(n-4)/2} and sqrt(t^2 + h^2(1 - t^2 u^2)) are non-increasing in u on [0, 1]!
    cap_lb = arb(2) * arb_omega(n - 2) * ((arb(1) - t2) ** (arb(n - 2) / arb(2))) if t_q < 1 else arb(0)
    pw_half = arb(n - 4) / arb(2)
    total = arb(0)
    for j in range(1, M + 1):
        u = arb(j) / arb(M)
        w = arb(1) - t2 * u * u
        rad = (t2 + h2 * w).sqrt()
        if n == 4:
            total = total + rad
        else:
            val = (w ** pw_half) * rad if (t_q < 1 or j < M) else arb(0)
            total = total + val
    return (cap_lb + arb(2) * arb_sigma(n - 3) * (total / arb(M))).lower()


def cert_n4_n5():
    """
    Certify Theorem 3: Cylinder C_{n, h} vs scaled Oblate Ellipsoid s_n * E_{n, c}
    for n = 4 (h = 1/5, c = 2/5) and n = 5 (h = 1/10, c = 1/4) over ALL theta in [0, pi/2],
    using pure-real arb monotone Riemann sums + Jet2Arb midpoint quadrature.
    """
    configs = [
        (4, Fraction(1, 5), Fraction(2, 5), Fraction(1003, 1000)),
        (5, Fraction(1, 10), Fraction(1, 4), Fraction(10015, 10000)),
    ]
    out = {}
    for n, h_q, c_q, goal_viol_q in configs:
        h = q_to_arb(h_q)
        c = q_to_arb(c_q)
        S_cyl = cyl_S_arb(n, h, M=128) if False else cyl_S_arb(n, h)
        S_ell = ell_S_arb(n, c, M=128)
        target_ratio = (S_cyl / S_ell) ** (arb(n - 2) / arb(n - 1))
        # Tighten stopping cutoff so certified violation ratio reflects the true macroscopic margin!
        strict_cutoff = target_ratio / (q_to_arb(goal_viol_q) ** (arb(n - 2) / arb(n - 1)))

        s_edge = (h * h) / (arb(1) + h * h)
        rat_edge = cyl_sec_regime1_upper_arb(n, s_edge, M=512) / ell_sec_arb(n, c, s_edge, M=128).lower()
        assert arb_lt(rat_edge, strict_cutoff), f"n={n} Regime I endpoint failed!"

        stack = [(Fraction(k, 16), Fraction(k + 1, 16)) for k in range(15, -1, -1)]
        max_rat_ub = rat_edge.upper()
        subs = 0
        min_w = Fraction(1, 1)
        while stack:
            lo_q, hi_q = stack.pop()
            cyl_ub = cyl_sec_regime2_upper_arb(n, h, lo_q, hi_q, M=512)
            t_lo_a = q_to_arb(lo_q)
            s_at_tlo = (h * h) / (t_lo_a * t_lo_a + h * h)
            ell_lb = ell_sec_arb(n, c, s_at_tlo, M=128).lower()
            rat_ub = cyl_ub / ell_lb
            if arb_lt(rat_ub, strict_cutoff):
                subs += 1
                if (hi_q - lo_q) < min_w:
                    min_w = hi_q - lo_q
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
        assert arb_gt(viol_lb, q_to_arb(goal_viol_q))
        out[str(n)] = {
            "h": str(h_q),
            "c": str(c_q),
            "M_cyl": 512,
            "M_ell": 128,
            "S_cyl": str(S_cyl),
            "S_ell": str(S_ell),
            "target_ratio": str(target_ratio),
            "max_section_ratio_upper": str(max_rat_ub),
            "scale_s_lower": str(s_lo),
            "scale_s_upper": str(s_hi),
            "violation_ratio_lower": str(viol_lb.lower()),
            "subintervals_certified": subs,
            "min_subinterval_width": str(min_w),
        }
    return out


# ==============================================================================
# PART 3: DIMENSIONS 6 <= n <= 99 (Theorem 2, finite range)
# Explicit Cylinder C_{n, h_n} vs Ball r_n * B_2^n (pure-real monotone Riemann sum)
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
    Certify Cylinder C_{n, h_n} vs Ball r_n B_2^n for EVERY integer 6 <= n <= 99
    using pure-real arb monotone left Riemann sums (zero acb, zero branch cuts).
    """
    all_dims = {}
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
        subs = 0
        max_M_used = 128
        while stack:
            lo_q, hi_q = stack.pop()
            # Start with fast M = 128 monotone left Riemann sum; refine M up to 4096 before bisecting t
            certified = False
            for M_try in (128, 512, 2048):
                A_ub = cyl_sec_regime2_upper_arb(n, h, lo_q, hi_q, M=M_try) / sig_nm2
                if arb_lt(A_ub, target_A):
                    certified = True
                    if M_try > max_M_used:
                        max_M_used = M_try
                    subs += 1
                    if arb_gt(A_ub, max_A_ub):
                        max_A_ub = A_ub
                    break
            if not certified:
                assert (hi_q - lo_q) > Fraction(1, 65536), f"n={n} failed on [{lo_q}, {hi_q}]"
                mid_q = (lo_q + hi_q) / 2
                stack.append((mid_q, hi_q))
                stack.append((lo_q, mid_q))

        viol_lb = S_norm / (max_A_ub ** (arb(n - 1) / arb(n - 2)))
        assert arb_gt(viol_lb, arb(1)), f"n={n} violation <= 1"
        if arb_lt(viol_lb.lower(), min_viol_all):
            min_viol_all = viol_lb.lower()
            worst_n = n
        all_dims[str(n)] = {
            "h": h_desc,
            "subs": subs,
            "max_M": max_M_used,
            "violation_ratio_lower": str(viol_lb.lower()),
        }
    return {
        "range": "6..99",
        "quadrature_method": "pure_real_arb_monotone_left_riemann",
        "all_94_dimensions_certified": True,
        "min_violation_ratio_lower": str(min_viol_all),
        "worst_n": worst_n,
        "all_dims": all_dims,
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
# PART 5: SHARPNESS OF n = 6 FOR CYLINDER VS BALL (n = 3, 4, 5, BOTH orientations)
# ==============================================================================
def cert_sharpness_n345():
    """
    Certify strictly that for n in {3, 4, 5} and ALL h > 0:
      (i) Forward orientation (C_{n, h}, r B_2^n):
          S(C_{n, h}) / sigma_{n-1} < (max_t A_{n, h}(t) / sigma_{n-2})^{(n-1)/(n-2)},
          certified via analytic tails + pure-real monotone Riemann witness bounds on [2/5, 3].
      (ii) Reverse orientation (r B_2^n, C_{n, h}):
          (min_theta A_{n, h}(theta) / sigma_{n-2})^{(n-1)/(n-2)} / (S(C_{n, h}) / sigma_{n-1})
          <= 1 / (c_n (1 + (n-1) h_*)) < 1, where d_n (1 + (n-2) h_*) = 1.
    """
    configs = {
        3: (Fraction(2, 5), Fraction(3, 1), Fraction(97, 100)),
        4: (Fraction(2, 5), Fraction(3, 1), Fraction(993, 1000)),
        5: (Fraction(2, 5), Fraction(3, 1), Fraction(9985, 10000)),
    }
    out = {}
    for n, (hmin_q, hmax_q, goal_ub_q) in configs.items():
        c_n = arb(2) * arb_omega(n - 1) / arb_sigma(n - 1)
        d_n = arb(2) * arb_omega(n - 2) / arb_sigma(n - 2)
        hmin = q_to_arb(hmin_q)
        hmax = q_to_arb(hmax_q)
        goal_ub = q_to_arb(goal_ub_q)

        # Reverse orientation analytic bound at h_* = (1/d_n - 1) / (n - 2)
        h_star = (arb(1) / d_n - arb(1)) / arb(n - 2)
        rev_denom = c_n * (arb(1) + arb(n - 1) * h_star)
        assert arb_gt(rev_denom, arb(1)), f"n={n} reverse orientation bound failed: {rev_denom}"
        rev_max_ub = (arb(1) / rev_denom).upper()

        # Forward orientation small-h tail
        tail1_val = c_n * (arb(1) + arb(n - 1) * hmin)
        assert arb_lt(tail1_val, arb(1)), f"n={n} tail1 failed: {tail1_val}"

        # Forward orientation large-h tail
        y_min = arb(1) + arb(n - 2) * hmax
        tail2_lhs = y_min ** (arb(1) / arb(n - 2))
        tail2_rhs = c_n * (arb(n - 1) / arb(n - 2)) / (d_n ** (arb(n - 1) / arb(n - 2)))
        assert arb_gt(tail2_lhs, tail2_rhs), f"n={n} tail2 failed: {tail2_lhs} <= {tail2_rhs}"

        witnesses = [
            Fraction(0, 1), Fraction(1, 4), Fraction(3, 10), Fraction(7, 20), Fraction(2, 5),
            Fraction(1, 2), Fraction(3, 5), Fraction(7, 10), Fraction(4, 5), Fraction(9, 10), Fraction(1, 1),
        ]
        stack = [
            (hmin_q + (hmax_q - hmin_q) * Fraction(k, 26),
             hmin_q + (hmax_q - hmin_q) * Fraction(k + 1, 26))
            for k in range(25, -1, -1)
        ]
        sig_nm2 = arb_sigma(n - 2)
        max_rat_ub = tail1_val.upper()
        subs = 0
        min_w = Fraction(3, 1)
        M_wit = 2048 if n == 5 else 512
        while stack:
            lo_q, hi_q = stack.pop()
            S_ub = c_n * (arb(1) + arb(n - 1) * q_to_arb(hi_q))
            h_lo = q_to_arb(lo_q)
            best_A_lb = arb(1)
            for w_q in witnesses:
                A_lb = cyl_sec_witness_lower_arb(n, h_lo, w_q, M=M_wit) / sig_nm2
                if arb_gt(A_lb, best_A_lb):
                    best_A_lb = A_lb
            rat_ub = S_ub / (best_A_lb ** (arb(n - 1) / arb(n - 2)))
            if arb_lt(rat_ub, goal_ub):
                subs += 1
                if (hi_q - lo_q) < min_w:
                    min_w = hi_q - lo_q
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
            "M_witness": M_wit,
            "tail1_upper": str(tail1_val.upper()),
            "tail2_gap_lower": str((tail2_lhs - tail2_rhs).lower()),
            "middle_max_ratio_upper": str(max_rat_ub),
            "subintervals_certified": subs,
            "min_subinterval_width": str(min_w),
            "reverse_orientation_denom_lower": str(rev_denom.lower()),
            "reverse_orientation_max_ratio_upper": str(rev_max_ub),
        }
    return out


def check_ast_zero_float(path):
    """Self-audit AST: verify (0 float literals, 0 float() calls, 0 float/complex imports)."""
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
            if node.module == "flint":
                for alias in node.names:
                    if alias.name == "acb":
                        bad_imports += 1
    assert (float_lits, float_calls, bad_imports) == (0, 0, 0), (
        f"AST check failed: {(float_lits, float_calls, bad_imports)}"
    )
    return (float_lits, float_calls, bad_imports)


def main():
    ast_tuple = check_ast_zero_float(os.path.abspath(__file__))
    print("AST_ZERO_FLOAT_AND_ZERO_ACB:", ast_tuple, flush=True)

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

    print("[5/5] Certifying Theorem 2 sharpness (both orientations, n = 3, 4, 5)...", flush=True)
    res_sharp = cert_sharpness_n345()
    for k, v in res_sharp.items():
        print(f"  Sharpness n={k} OK: fwd_max <= {v['middle_max_ratio_upper']} < 1 (subs={v['subintervals_certified']}), "
              f"rev_max <= {v['reverse_orientation_max_ratio_upper']} < 1", flush=True)

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certified_constants.json")
    payload = {
        "ast_zero_float": list(ast_tuple),
        "zero_acb_pure_real": True,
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
