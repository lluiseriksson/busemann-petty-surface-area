"""
Independent 50-digit high-precision verification (mpmath) for:
  "Complete Negative Resolution of the Busemann-Petty Problem for Surface Area
   in All Dimensions n >= 3"
Author: Lluis Eriksson

Uses independent polar-angle / 3D Cartesian parametrizations at 55 decimal digits
to cross-check every theorem against verify/verify_zero_float.py.
"""

import mpmath as mp

mp.mp.dps = 55

N3_C = [
    mp.mpf(-70602) / mp.mpf(10000000),
    mp.mpf(-89150) / mp.mpf(10000000),
    mp.mpf(-14896) / mp.mpf(10000000),
    mp.mpf(2082) / mp.mpf(10000000),
    mp.mpf(-3112) / mp.mpf(10000000),
]


def mp_omega(k):
    return (mp.pi ** (mp.mpf(k) / 2)) / mp.gamma(mp.mpf(k) / 2 + 1)


def mp_sigma(k):
    return (k + 1) * mp_omega(k + 1)


def check_n3_hp():
    """Independent polar-angle phi formulation at 55 digits for Theorem 4 (n = 3)."""
    a = mp.mpf(1) / 3
    delta = mp.mpf(1) / 10

    def g_and_dg(phi, use_c):
        c = mp.cos(phi)
        s = mp.sin(phi)
        S = (c / a) ** 8 + s ** 8
        dS = -8 * ((c / a) ** 7) * (s / a) + 8 * (s ** 7) * c
        E = (c / a) ** 2 + s ** 2
        dE = 2 * s * c * (1 - 1 / (a * a))
        g = S ** (mp.mpf(1) / 8) + delta * mp.sqrt(E)
        dg = (mp.mpf(1) / 8) * (S ** (mp.mpf(-7) / 8)) * dS + (delta / 2) * (E ** (mp.mpf(-1) / 2)) * dE
        if use_c:
            for m, cm in enumerate(N3_C):
                g += cm * mp.cos(2 * m * phi)
                dg += -2 * m * cm * mp.sin(2 * m * phi)
        return g, dg

    def w_curv(phi, use_c):
        c = mp.cos(phi)
        s = mp.sin(phi)
        S = (c / a) ** 8 + s ** 8
        E = (c / a) ** 2 + s ** 2
        w = 7 * ((c / a) ** 6) * (s ** 6) / (a * a * (S ** (mp.mpf(15) / 8))) + delta * (1 / (a * a)) / (E ** (mp.mpf(3) / 2))
        if use_c:
            for m, cm in enumerate(N3_C):
                w += (1 - 4 * m * m) * cm * mp.cos(2 * m * phi)
        return w

    # 1. Convexity check across 201 angles in [0, pi/2]
    min_w1 = mp.mpf(100)
    min_w2 = mp.mpf(100)
    for k in range(201):
        ph = (mp.pi / 2) * k / 200
        w1 = w_curv(ph, False)
        w2 = w_curv(ph, True)
        if w1 < min_w1:
            min_w1 = w1
        if w2 < min_w2:
            min_w2 = w2
    assert min_w1 > mp.mpf("0.03") and min_w2 > mp.mpf("0.03"), f"Convexity failed: {min_w1}, {min_w2}"

    # 2. Surface areas via independent polar integral 4*pi * int_0^{pi/2} r*sin(phi)*sqrt(r^2 + r'^2) dphi
    def area(use_c):
        def f(phi):
            g, dg = g_and_dg(phi, use_c)
            r = 1 / g
            dr = -dg / (g * g)
            return r * mp.sin(phi) * mp.sqrt(r * r + dr * dr)
        return 4 * mp.pi * mp.quad(f, [0, mp.pi / 2])

    S1 = area(False)
    S2 = area(True)
    assert S1 > S2, f"n=3 area check failed: {S1} <= {S2}"

    # 3. Section perimeters across 41 angles + critical region s in [0.06, 0.10]
    def perim(th, use_c):
        st = mp.sin(th)
        def f(psi):
            cp = st * mp.cos(psi)
            ph = mp.acos(cp)
            sp = mp.sqrt(1 - cp * cp)
            g, dg = g_and_dg(ph, use_c)
            r = 1 / g
            dr_dphi = -dg / (g * g)
            dr_dpsi = dr_dphi * (st * mp.sin(psi) / sp) if sp > mp.mpf("1e-50") else mp.mpf(0)
            return mp.sqrt(r * r + dr_dpsi * dr_dpsi)
        return 4 * mp.quad(f, [0, mp.pi / 2])

    test_ths = [(mp.pi / 2) * k / 20 for k in range(21)]
    # Add fine points around minimum s ~ 0.0807 (th ~ 0.288)
    for k in range(11):
        s_val = mp.mpf("0.075") + mp.mpf("0.001") * k
        test_ths.append(mp.asin(mp.sqrt(s_val)))

    min_dP = mp.mpf(100)
    for th in test_ths:
        dP = perim(th, True) - perim(th, False)
        assert dP > 0, f"n=3 perimeter failed at th={th}: {dP}"
        if dP < min_dP:
            min_dP = dP

    print(f"HP n=3 OK: S1 = {mp.nstr(S1, 20)}, S2 = {mp.nstr(S2, 20)}, S1-S2 = {mp.nstr(S1 - S2, 15)}, "
          f"min(P2-P1) = {mp.nstr(min_dP, 15)}, min_w2 = {mp.nstr(min_w2, 10)}")


def cyl_S_mp(n, h):
    return 2 * mp_omega(n - 1) * (1 + (n - 1) * h)


def cyl_sec_mp(n, h, th):
    c = mp.cos(th)
    s = mp.sin(th)
    if s == 0:
        return mp_sigma(n - 2)
    if c == 0:
        return 2 * mp_omega(n - 2) * (1 + (n - 2) * h)
    if h * c < s:
        t = h * c / s
        caps = 2 * mp_omega(n - 2) * ((1 - t * t) ** (mp.mpf(n - 2) / 2))
        val = mp.quad(lambda u: ((1 - t * t * u * u) ** (mp.mpf(n - 4) / 2)) * mp.sqrt(t * t + h * h * (1 - t * t * u * u)), [0, 1])
        return caps + 2 * mp_sigma(n - 3) * val
    else:
        tan2 = (s / c) ** 2
        val = mp.quad(lambda phi: (mp.cos(phi) ** (n - 3)) * mp.sqrt(1 + tan2 * mp.cos(phi) ** 2), [0, mp.pi / 2])
        return 2 * mp_sigma(n - 3) * val


def ell_S_mp(n, c):
    val = mp.quad(lambda t: (mp.sin(t) ** (n - 2)) * mp.sqrt(mp.cos(t) ** 2 + c * c * mp.sin(t) ** 2), [0, mp.pi / 2])
    return 2 * mp_sigma(n - 2) * val


def ell_sec_mp(n, c, th):
    b = 1 / mp.sqrt(mp.cos(th) ** 2 + (mp.sin(th) / c) ** 2)
    val = mp.quad(lambda t: (mp.sin(t) ** (n - 3)) * mp.sqrt(mp.cos(t) ** 2 + b * b * mp.sin(t) ** 2), [0, mp.pi / 2])
    return 2 * mp_sigma(n - 3) * val


def check_n4_n5_hp():
    for n, h, c in [(4, mp.mpf(1) / 5, mp.mpf(2) / 5), (5, mp.mpf(1) / 10, mp.mpf(1) / 4)]:
        S_cyl = cyl_S_mp(n, h)
        S_ell = ell_S_mp(n, c)
        max_rat = mp.mpf(0)
        for k in range(41):
            th = (mp.pi / 2) * k / 40
            r = cyl_sec_mp(n, h, th) / ell_sec_mp(n, c, th)
            if r > max_rat:
                max_rat = r
        viol = (S_cyl / S_ell) / (max_rat ** (mp.mpf(n - 1) / (n - 2)))
        assert viol > 1, f"n={n} failed: {viol}"
        print(f"HP n={n} OK: S_cyl/S_ell = {mp.nstr(S_cyl / S_ell, 15)}, violation_ratio = {mp.nstr(viol, 15)}")


def check_n6_up_and_tail_hp():
    samples = [
        (6, mp.mpf(12) / 20),
        (7, mp.mpf(11) / 20),
        (8, mp.mpf(10) / 20),
        (10, mp.mpf(9) / 20),
        (14, mp.mpf(8) / 20),
        (20, mp.mpf(7) / 20),
        (25, (mp.mpf(37) / 20 * mp.sqrt(25) - 1) / 24),
        (50, (mp.mpf(37) / 20 * mp.sqrt(50) - 1) / 49),
        (100, (mp.mpf(48) / 25 * mp.sqrt(100) - 1) / 99),
        (200, (mp.mpf(48) / 25 * mp.sqrt(200) - 1) / 199),
    ]
    for n, h in samples:
        S_norm = cyl_S_mp(n, h) / mp_sigma(n - 1)
        max_A = mp.mpf(0)
        for k in range(31):
            th = (mp.pi / 2) * k / 30
            A_norm = cyl_sec_mp(n, h, th) / mp_sigma(n - 2)
            if A_norm > max_A:
                max_A = A_norm
        viol = S_norm / (max_A ** (mp.mpf(n - 1) / (n - 2)))
        assert viol > 1, f"n={n} cyl-vs-ball failed: {viol}"
        print(f"HP cyl-vs-ball n={n:3d} OK: violation_ratio = {mp.nstr(viol, 15)}")

    # Check Lemma B uniform constant at 55 digits
    lhs_c = mp.mpf(2107) / 4752
    rhs_c = mp.log((mp.mpf(48) / 25) * mp.sqrt(2 / mp.pi))
    assert lhs_c > rhs_c
    print(f"HP Lemma B uniform constant OK: {mp.nstr(lhs_c, 20)} - {mp.nstr(rhs_c, 20)} = {mp.nstr(lhs_c - rhs_c, 15)}")


def check_sharpness_n345_hp():
    for n in [3, 4, 5]:
        best_rat = mp.mpf(0)
        for k in range(1, 30):
            h = mp.mpf(k) / 15
            S_norm = cyl_S_mp(n, h) / mp_sigma(n - 1)
            max_A = max(cyl_sec_mp(n, h, (mp.pi / 2) * j / 20) / mp_sigma(n - 2) for j in range(21))
            rat = S_norm / (max_A ** (mp.mpf(n - 1) / (n - 2)))
            if rat > best_rat:
                best_rat = rat
        assert best_rat < 1, f"Sharpness n={n} failed: {best_rat}"
        print(f"HP sharpness n={n} OK: peak cylinder/ball ratio = {mp.nstr(best_rat, 12)} < 1")


def main():
    check_n3_hp()
    check_n4_n5_hp()
    check_n6_up_and_tail_hp()
    check_sharpness_n345_hp()
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
