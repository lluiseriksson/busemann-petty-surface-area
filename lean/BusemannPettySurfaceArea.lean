/-
  BusemannPettySurfaceArea.lean
  Standalone Lean 4.36.0 (Init-only) formalization of the core algebraic pillars for:
    "Complete Negative Resolution of the Busemann-Petty Problem for Surface Area
     in All Dimensions n >= 3"
  Author: Lluis Eriksson
  License: MIT

  Zero external dependencies (Init-only).
  Zero sorry, zero admit, zero native_decide, axioms <= {propext, Quot.sound}.
-/

namespace BusemannPettySurfaceArea

/-! ### Constructive univariate and bivariate integer polynomial reflection -/

private def eval1 (x : Int) : List Int -> Int
  | [] => 0
  | c :: cs => c + x * eval1 x cs

private def add1 : List Int -> List Int -> List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add1 p q

private def scale1 (s : Int) : List Int -> List Int
  | [] => []
  | a :: p => (s * a) :: scale1 s p

private def mul1 : List Int -> List Int -> List Int
  | [], _ => []
  | a :: p, q => add1 (scale1 a q) (0 :: mul1 p q)

private theorem eval1_add (x : Int) (p q : List Int) :
    eval1 x (add1 p q) = eval1 x p + eval1 x q := by
  induction p generalizing q with
  | nil => simp [add1, eval1]
  | cons a p ih =>
    cases q with
    | nil => simp [add1, eval1]
    | cons b q =>
      simp only [add1, eval1, ih, Int.mul_add]
      omega

private theorem eval1_scale (x s : Int) (p : List Int) :
    eval1 x (scale1 s p) = s * eval1 x p := by
  induction p with
  | nil => simp [scale1, eval1]
  | cons a p ih =>
    simp only [scale1, eval1, ih, Int.mul_add]
    have h : x * (s * eval1 x p) = s * (x * eval1 x p) := by
      rw [← Int.mul_assoc, Int.mul_comm x s, Int.mul_assoc]
    rw [h]

private theorem eval1_mul (x : Int) (p q : List Int) :
    eval1 x (mul1 p q) = eval1 x p * eval1 x q := by
  induction p with
  | nil => simp [mul1, eval1]
  | cons a p ih =>
    simp only [mul1, eval1_add, eval1_scale, eval1, ih, Int.add_mul, Int.zero_add, Int.mul_assoc]

private def eval2 (a q : Int) : List (List Int) -> Int
  | [] => 0
  | p :: ps => eval1 q p + a * eval2 a q ps

private def add2 : List (List Int) -> List (List Int) -> List (List Int)
  | [], y => y
  | x, [] => x
  | p :: ps, r :: rs => add1 p r :: add2 ps rs

private def scale2 (s : List Int) : List (List Int) -> List (List Int)
  | [] => []
  | p :: ps => mul1 s p :: scale2 s ps

private def mul2 : List (List Int) -> List (List Int) -> List (List Int)
  | [], _ => []
  | p :: ps, y => add2 (scale2 p y) ([] :: mul2 ps y)

private theorem eval2_add (a q : Int) (x y : List (List Int)) :
    eval2 a q (add2 x y) = eval2 a q x + eval2 a q y := by
  induction x generalizing y with
  | nil => simp [add2, eval2]
  | cons p ps ih =>
    cases y with
    | nil => simp [add2, eval2]
    | cons r rs =>
      simp only [add2, eval2, eval1_add, ih, Int.mul_add]
      omega

private theorem eval2_scale (a q : Int) (s : List Int) (x : List (List Int)) :
    eval2 a q (scale2 s x) = eval1 q s * eval2 a q x := by
  induction x with
  | nil => simp [scale2, eval2]
  | cons p ps ih =>
    simp only [scale2, eval2, eval1_mul, ih, Int.mul_add]
    have h : a * (eval1 q s * eval2 a q ps) = eval1 q s * (a * eval2 a q ps) := by
      rw [← Int.mul_assoc, Int.mul_comm a (eval1 q s), Int.mul_assoc]
    rw [h]

private theorem eval2_mul (a q : Int) (x y : List (List Int)) :
    eval2 a q (mul2 x y) = eval2 a q x * eval2 a q y := by
  induction x with
  | nil => simp [mul2, eval2]
  | cons p ps ih =>
    simp only [mul2, eval2_add, eval2_scale, eval2, eval1, ih, Int.add_mul, Int.zero_add, Int.mul_assoc]

/-! ### Elementary sign lemmas -/

private theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  by_cases hx : 0 <= x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 <= -x := by omega
    have hmul : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have heq : (-x) * (-x) = x * x := by simp [Int.neg_mul, Int.mul_neg]
    omega

private theorem int_pow4_nonneg (x : Int) : 0 <= x * x * x * x := by
  have h1 : 0 <= x * x := int_sq_nonneg x
  have h2 : 0 <= (x * x) * (x * x) := Int.mul_nonneg h1 h1
  have heq : x * x * x * x = (x * x) * (x * x) := by simp only [Int.mul_assoc]
  omega

private theorem int_pow4_pos_of_pos {x : Int} (hx : 0 < x) : 0 < x * x * x * x := by
  have h2 : 0 < x * x := Int.mul_pos hx hx
  have h3 : 0 < x * x * x := Int.mul_pos h2 hx
  exact Int.mul_pos h3 hx

/-! ### Main formalized theorems -/

/-- Theorem 1 (Telescoping Gamma-ratio upper bound identity):
    With U(k) = k + 1/2 + 1/(8k) = (8k^2 + 4k + 1) / (8k), clearing the
    positive denominator 8 k (k+1)^2 (k+2) gives the exact positive remainder
    3k + 8 for all k : Int. Together with the Wallis limit u_k / U(k) -> 1,
    this yields 2*pi * (omega_{k-1}/omega_k)^2 < k + 1/2 + 1/(8k) for all k >= 1. -/
theorem gamma_telescoping_identity (k : Int) :
    (8 * k * k + 4 * k + 1) * (k + 2) * (k + 2) * (k + 2) =
    (8 * (k + 2) * (k + 2) + 4 * (k + 2) + 1) * k * (k + 1) * (k + 1) + (3 * k + 8) := by
  have hL : (8 * k * k + 4 * k + 1) * (k + 2) * (k + 2) * (k + 2) =
      eval1 k (mul1 (mul1 (mul1 [1, 4, 8] [2, 1]) [2, 1]) [2, 1]) := by
    simp only [eval1_mul, eval1, Int.mul_zero, Int.add_zero]
    have h1 : 1 + k * (4 + k * 8) = 8 * k * k + 4 * k + 1 := by
      simp only [Int.mul_add]
      have c1 : k * 4 = 4 * k := Int.mul_comm k 4
      have c2 : k * (k * 8) = 8 * k * k := by
        rw [← Int.mul_assoc, Int.mul_comm (k * k) 8, Int.mul_assoc]
      rw [c1, c2]; omega
    have h2 : 2 + k * 1 = k + 2 := by rw [Int.mul_one]; omega
    rw [h1, h2]
  have hR : (8 * (k + 2) * (k + 2) + 4 * (k + 2) + 1) * k * (k + 1) * (k + 1) + (3 * k + 8) =
      eval1 k (add1 (mul1 (mul1 (mul1 (add1 (add1 (scale1 8 (mul1 [2, 1] [2, 1])) (scale1 4 [2, 1])) [1]) [0, 1]) [1, 1]) [1, 1]) [8, 3]) := by
    simp only [eval1_add, eval1_mul, eval1_scale, eval1, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one]
    have h1 : 2 + k = k + 2 := by omega
    have h2 : 1 + k = k + 1 := by omega
    have h3 : 8 + k * 3 = 3 * k + 8 := by rw [Int.mul_comm k 3]; omega
    have h4 : 8 * (k + 2) * (k + 2) = 8 * ((k + 2) * (k + 2)) := Int.mul_assoc 8 (k + 2) (k + 2)
    rw [h1, h2, h3, h4]
  have heq :
      mul1 (mul1 (mul1 [1, 4, 8] [2, 1]) [2, 1]) [2, 1] =
      add1 (mul1 (mul1 (mul1 (add1 (add1 (scale1 8 (mul1 [2, 1] [2, 1])) (scale1 4 [2, 1])) [1]) [0, 1]) [1, 1]) [1, 1]) [8, 3] := by
    decide
  rw [hL, hR, heq]

theorem gamma_telescoping_strict (k : Int) (hk : 1 <= k) :
    (8 * (k + 2) * (k + 2) + 4 * (k + 2) + 1) * k * (k + 1) * (k + 1) <
    (8 * k * k + 4 * k + 1) * (k + 2) * (k + 2) * (k + 2) := by
  have h := gamma_telescoping_identity k
  omega

/-- Theorem 2 (Elementary square-root upper bound, cleared form):
    For all a, b : Int, 4 * b * (a + b) <= (2 * b + a)^2 with nonnegative slack a^2. -/
theorem sqrt_upper_bound_identity (a b : Int) :
    (2 * b + a) * (2 * b + a) = 4 * b * (a + b) + a * a := by
  have hL : (2 * b + a) * (2 * b + a) = eval2 a b (mul2 [[0, 2], [1]] [[0, 2], [1]]) := by
    simp only [eval2_mul, eval2, eval1, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one]
    have h1 : b * 2 = 2 * b := Int.mul_comm b 2
    rw [h1]
  have hR : 4 * b * (a + b) + a * a =
      eval2 a b (add2 (mul2 [[0, 4]] [[0, 1], [1]]) (mul2 [[0], [1]] [[0], [1]])) := by
    simp only [eval2_add, eval2_mul, eval2, eval1, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one]
    have h1 : b * 4 = 4 * b := Int.mul_comm b 4
    have h2 : b + a = a + b := by omega
    rw [h1, h2]
  have heq :
      mul2 [[0, 2], [1]] [[0, 2], [1]] =
      add2 (mul2 [[0, 4]] [[0, 1], [1]]) (mul2 [[0], [1]] [[0], [1]]) := by
    decide
  rw [hL, hR, heq]

theorem sqrt_upper_bound_cleared (a b : Int) :
    4 * b * (a + b) <= (2 * b + a) * (2 * b + a) := by
  have hsq : 0 <= a * a := int_sq_nonneg a
  have hid := sqrt_upper_bound_identity a b
  omega

/-- Theorem 3 (Radial-to-gauge curvature identity):
    Clearing g^4 in rho^2 + 2 (rho')^2 - rho rho'' for rho = 1 / g yields g * (g + g''). -/
theorem radial_gauge_curvature_identity (g dg ddg : Int) :
    g * g + 2 * dg * dg - (-ddg * g + 2 * dg * dg) = g * (g + ddg) := by
  have h1 : g * (g + ddg) = g * g + g * ddg := Int.mul_add g g ddg
  have h2 : g * ddg = ddg * g := Int.mul_comm g ddg
  have h3 : -ddg * g = -(ddg * g) := Int.neg_mul ddg g
  omega

/-- Theorem 4a (Lemma B lower-bound denominator product for all m = n - 1 >= 1):
    Clearing 768 m^3 in (1 - (91/96)/m) * (1 + 1/(2m) + 1/(8m^2)) < 1 - (43/96)/m. -/
theorem lemmaB_lhs_denominator_identity (m : Int) :
    (96 * m - 91) * (8 * m * m + 4 * m + 1) + (268 * m + 91) =
    8 * m * m * (96 * m - 43) := by
  have hL : (96 * m - 91) * (8 * m * m + 4 * m + 1) + (268 * m + 91) =
      eval1 m (add1 (mul1 [-91, 96] [1, 4, 8]) [91, 268]) := by
    simp only [eval1_add, eval1_mul, eval1, Int.mul_zero, Int.add_zero]
    have h1 : -91 + m * 96 = 96 * m - 91 := by rw [Int.mul_comm m 96]; omega
    have h2 : 1 + m * (4 + m * 8) = 8 * m * m + 4 * m + 1 := by
      simp only [Int.mul_add]
      have c1 : m * 4 = 4 * m := Int.mul_comm m 4
      have c2 : m * (m * 8) = 8 * m * m := by
        rw [← Int.mul_assoc, Int.mul_comm (m * m) 8, Int.mul_assoc]
      rw [c1, c2]; omega
    have h3 : 91 + m * 268 = 268 * m + 91 := by rw [Int.mul_comm m 268]; omega
    rw [h1, h2, h3]
  have hR : 8 * m * m * (96 * m - 43) = eval1 m (mul1 [0, 0, 8] [-43, 96]) := by
    simp only [eval1_mul, eval1, Int.mul_zero, Int.add_zero, Int.zero_add]
    have h1 : m * (m * 8) = 8 * m * m := by
      rw [← Int.mul_assoc, Int.mul_comm (m * m) 8, Int.mul_assoc]
    have h2 : -43 + m * 96 = 96 * m - 43 := by rw [Int.mul_comm m 96]; omega
    rw [h1, h2]
  have heq : add1 (mul1 [-91, 96] [1, 4, 8]) [91, 268] = mul1 [0, 0, 8] [-43, 96] := by
    decide
  rw [hL, hR, heq]

theorem lemmaB_lhs_denominator_strict (m : Int) (hm : 1 <= m) :
    (96 * m - 91) * (8 * m * m + 4 * m + 1) < 8 * m * m * (96 * m - 43) := by
  have h := lemmaB_lhs_denominator_identity m
  omega

/-- Theorem 4b (Lemma B upper-bound quadratic slack for all m = n - 1 >= 2):
    Clearing 200 m in (m + 4/5)^2 > m^2 + (3/2) m + 5/8 + 1/(8m). -/
theorem lemmaB_rhs_quad_identity (m : Int) :
    8 * m * (5 * m + 4) * (5 * m + 4) =
    (200 * m * m * m + 300 * m * m + 125 * m + 25) + (20 * (m * m) + 3 * m - 25) := by
  have hL : 8 * m * (5 * m + 4) * (5 * m + 4) =
      eval1 m (mul1 (mul1 [0, 8] [4, 5]) [4, 5]) := by
    simp only [eval1_mul, eval1, Int.mul_zero, Int.add_zero, Int.zero_add]
    have h1 : m * 8 = 8 * m := Int.mul_comm m 8
    have h2 : 4 + m * 5 = 5 * m + 4 := by rw [Int.mul_comm m 5]; omega
    rw [h1, h2]
  have hR : (200 * m * m * m + 300 * m * m + 125 * m + 25) + (20 * (m * m) + 3 * m - 25) =
      eval1 m (add1 [25, 125, 300, 200] [-25, 3, 20]) := by
    simp only [eval1_add, eval1, Int.mul_zero, Int.add_zero]
    have c1 : m * (125 + m * (300 + m * 200)) = 200 * m * m * m + 300 * m * m + 125 * m := by
      simp only [Int.mul_add]
      have a1 : m * 125 = 125 * m := Int.mul_comm m 125
      have a2 : m * (m * 300) = 300 * m * m := by
        rw [← Int.mul_assoc, Int.mul_comm (m * m) 300, Int.mul_assoc]
      have a3 : m * (m * (m * 200)) = 200 * m * m * m := by
        rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (m * m * m) 200]
        simp only [Int.mul_assoc]
      rw [a1, a2, a3]; omega
    have c2 : m * (3 + m * 20) = 20 * (m * m) + 3 * m := by
      simp only [Int.mul_add]
      have a1 : m * 3 = 3 * m := Int.mul_comm m 3
      have a2 : m * (m * 20) = 20 * (m * m) := by
        rw [← Int.mul_assoc, Int.mul_comm (m * m) 20]
      rw [a1, a2]; omega
    rw [c1, c2]; omega
  have heq : mul1 (mul1 [0, 8] [4, 5]) [4, 5] = add1 [25, 125, 300, 200] [-25, 3, 20] := by
    decide
  rw [hL, hR, heq]

theorem lemmaB_rhs_quad_strict (m : Int) (hm : 2 <= m) :
    200 * m * m * m + 300 * m * m + 125 * m + 25 <
    8 * m * (5 * m + 4) * (5 * m + 4) := by
  have hsq : 0 <= (m - 2) * (m - 2) := int_sq_nonneg (m - 2)
  have hmul : 4 <= m * m := by
    have hexp : (m - 2) * (m - 2) = m * m - 4 * m + 4 := by
      simp only [Int.mul_sub, Int.sub_mul]
      have c : m * 2 = 2 * m := Int.mul_comm m 2
      rw [c]; omega
    omega
  have hid := lemmaB_rhs_quad_identity m
  omega

/-- Theorem 4c (Lemma B contraction factor (1 + 4/(5m)) * (1 - 91/(96m)) < 1 for all m >= 1):
    Clearing 480 m^2 gives (5m + 4)(96m - 91) < 480 m^2. -/
theorem lemmaB_rhs_contraction_identity (m : Int) :
    (5 * m + 4) * (96 * m - 91) + (71 * m + 364) = 480 * m * m := by
  have hL : (5 * m + 4) * (96 * m - 91) + (71 * m + 364) =
      eval1 m (add1 (mul1 [4, 5] [-91, 96]) [364, 71]) := by
    simp only [eval1_add, eval1_mul, eval1, Int.mul_zero, Int.add_zero]
    have h1 : 4 + m * 5 = 5 * m + 4 := by rw [Int.mul_comm m 5]; omega
    have h2 : -91 + m * 96 = 96 * m - 91 := by rw [Int.mul_comm m 96]; omega
    have h3 : 364 + m * 71 = 71 * m + 364 := by rw [Int.mul_comm m 71]; omega
    rw [h1, h2, h3]
  have hR : 480 * m * m = eval1 m [0, 0, 480] := by
    simp only [eval1, Int.mul_zero, Int.add_zero, Int.zero_add]
    rw [← Int.mul_assoc, Int.mul_comm (m * m) 480, Int.mul_assoc]
  have heq : add1 (mul1 [4, 5] [-91, 96]) [364, 71] = [0, 0, 480] := by
    decide
  rw [hL, hR, heq]

theorem lemmaB_rhs_contraction_strict (m : Int) (hm : 1 <= m) :
    (5 * m + 4) * (96 * m - 91) < 480 * m * m := by
  have h := lemmaB_rhs_contraction_identity m
  omega

/-- Theorem 5 (Exact degree-4 Bernstein positivity certificate for Region I, all n >= 100):
    With D = 378378 * 10^16 and P(t) = -D * R((81/25) * t) = sum_{j=0}^4 P_j t^j,
    homogenizing t = a / q (0 <= a <= q, q > 0) gives the exact Bernstein expansion
      sum_{j=0}^4 P_j a^j q^(4-j) = sum_{k=0}^4 B_k * C(4,k) * a^k * (q - a)^(4-k) > 0,
    certifying R(x) < 0 for every real x in [0, 81/25] and every n >= 100. -/
def P0 : Int :=  62568604000000000000
def P1 : Int :=  13726318702320000000
def P2 : Int := -51826632547339440000
def P3 : Int :=  30824404153467065892
def P4 : Int := -26997603938309812500

def B0 : Int := 62568604000000000000
def B1 : Int := 66000183675580000000
def B2 : Int := 60793991259936760000
def B3 : Int := 54656127791437046473
def B4 : Int := 28295090370137813392

private theorem q_pow_eval1 (c q : Int) :
    eval1 q [0, 0, 0, 0, c] = c * q * q * q * q := by
  simp only [eval1, Int.mul_zero, Int.add_zero, Int.zero_add]
  rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (q * q * q * q) c]
  simp only [Int.mul_assoc]

private theorem q3_eval1 (c q : Int) :
    eval1 q [0, 0, 0, c] = c * q * q * q := by
  simp only [eval1, Int.mul_zero, Int.add_zero, Int.zero_add]
  rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (q * q * q) c]
  simp only [Int.mul_assoc]

private theorem q2_eval1 (c q : Int) :
    eval1 q [0, 0, c] = c * q * q := by
  simp only [eval1, Int.mul_zero, Int.add_zero, Int.zero_add]
  rw [← Int.mul_assoc, Int.mul_comm (q * q) c, Int.mul_assoc]

private theorem q1_eval1 (c q : Int) :
    eval1 q [0, c] = c * q := by
  simp only [eval1, Int.mul_zero, Int.add_zero, Int.zero_add]
  exact Int.mul_comm q c

theorem region1_bernstein_identity (a q : Int) :
    P0 * q * q * q * q +
    P1 * a * q * q * q +
    P2 * a * a * q * q +
    P3 * a * a * a * q +
    P4 * a * a * a * a =
    B0 * ((q - a) * (q - a) * (q - a) * (q - a)) +
    4 * B1 * a * ((q - a) * (q - a) * (q - a)) +
    6 * B2 * a * a * ((q - a) * (q - a)) +
    4 * B3 * a * a * a * (q - a) +
    B4 * a * a * a * a := by
  let polyL : List (List Int) :=
    [[0, 0, 0, 0, P0], [0, 0, 0, P1], [0, 0, P2], [0, P3], [P4]]
  let qma : List (List Int) := [[0, 1], [-1]]
  let qma2 := mul2 qma qma
  let qma3 := mul2 qma2 qma
  let qma4 := mul2 qma3 qma
  let polyR : List (List Int) :=
    add2 (add2 (add2 (add2
      (scale2 [B0] qma4)
      (mul2 [[0], [4 * B1]] qma3))
      (mul2 [[0], [0], [6 * B2]] qma2))
      (mul2 [[0], [0], [0], [4 * B3]] qma))
      [[0], [0], [0], [0], [B4]]
  have hL :
      P0 * q * q * q * q + P1 * a * q * q * q + P2 * a * a * q * q +
      P3 * a * a * a * q + P4 * a * a * a * a = eval2 a q polyL := by
    simp only [polyL, eval2]
    rw [q_pow_eval1, q3_eval1, q2_eval1, q1_eval1]
    simp only [eval1, Int.mul_zero, Int.add_zero, Int.mul_add]
    have t1 : a * (P1 * q * q * q) = P1 * a * q * q * q := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc a P1, Int.mul_comm a P1]
      simp only [Int.mul_assoc]
    have t2 : a * (a * (P2 * q * q)) = P2 * a * a * q * q := by
      rw [← Int.mul_assoc, Int.mul_assoc P2 q q, ← Int.mul_assoc (a * a) P2, Int.mul_comm (a * a) P2]
      simp only [Int.mul_assoc]
    have t3 : a * (a * (a * (P3 * q))) = P3 * a * a * a * q := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc (a * a * a) P3, Int.mul_comm (a * a * a) P3]
      simp only [Int.mul_assoc]
    have t4 : a * (a * (a * (a * P4))) = P4 * a * a * a * a := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (a * a * a * a) P4]
      simp only [Int.mul_assoc]
    rw [t1, t2, t3, t4]; omega
  have hqma : eval2 a q qma = q - a := by
    simp only [qma, eval2, eval1, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one, Int.mul_neg]
    omega
  have hR :
      B0 * ((q - a) * (q - a) * (q - a) * (q - a)) +
      4 * B1 * a * ((q - a) * (q - a) * (q - a)) +
      6 * B2 * a * a * ((q - a) * (q - a)) +
      4 * B3 * a * a * a * (q - a) +
      B4 * a * a * a * a = eval2 a q polyR := by
    simp only [polyR, qma4, qma3, qma2, eval2_add, eval2_mul, eval2_scale, hqma,
               eval2, eval1, Int.mul_zero, Int.add_zero, Int.zero_add]
    have s1 : a * (4 * B1) = 4 * B1 * a := Int.mul_comm a (4 * B1)
    have s2 : a * (a * (6 * B2)) = 6 * B2 * a * a := by
      rw [← Int.mul_assoc, Int.mul_comm (a * a) (6 * B2)]
      simp only [Int.mul_assoc]
    have s3 : a * (a * (a * (4 * B3))) = 4 * B3 * a * a * a := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (a * a * a) (4 * B3)]
      simp only [Int.mul_assoc]
    have s4 : a * (a * (a * (a * B4))) = B4 * a * a * a * a := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (a * a * a * a) B4]
      simp only [Int.mul_assoc]
    rw [s1, s2, s3, s4]
  have heq : polyL = polyR := by decide
  rw [hL, hR, heq]

theorem region1_poly_strict_pos (a q : Int) (ha : 0 <= a) (haq : a <= q) (hq : 0 < q) :
    0 < P0 * q * q * q * q +
        P1 * a * q * q * q +
        P2 * a * a * q * q +
        P3 * a * a * a * q +
        P4 * a * a * a * a := by
  rw [region1_bernstein_identity a q]
  have hqa : 0 <= q - a := by omega
  have h0 : 0 <= B0 * ((q - a) * (q - a) * (q - a) * (q - a)) :=
    Int.mul_nonneg (by decide) (int_pow4_nonneg (q - a))
  have h1 : 0 <= 4 * B1 * a * ((q - a) * (q - a) * (q - a)) := by
    have hp1 : 0 <= (q - a) * (q - a) := Int.mul_nonneg hqa hqa
    have hp2 : 0 <= (q - a) * (q - a) * (q - a) := Int.mul_nonneg hp1 hqa
    have hc : 0 <= 4 * B1 * a := Int.mul_nonneg (by decide) ha
    exact Int.mul_nonneg hc hp2
  have h2 : 0 <= 6 * B2 * a * a * ((q - a) * (q - a)) := by
    have hp : 0 <= (q - a) * (q - a) := Int.mul_nonneg hqa hqa
    have hc1 : 0 <= 6 * B2 * a := Int.mul_nonneg (by decide) ha
    have hc2 : 0 <= 6 * B2 * a * a := Int.mul_nonneg hc1 ha
    exact Int.mul_nonneg hc2 hp
  have h3 : 0 <= 4 * B3 * a * a * a * (q - a) := by
    have hc1 : 0 <= 4 * B3 * a := Int.mul_nonneg (by decide) ha
    have hc2 : 0 <= 4 * B3 * a * a := Int.mul_nonneg hc1 ha
    have hc3 : 0 <= 4 * B3 * a * a * a := Int.mul_nonneg hc2 ha
    exact Int.mul_nonneg hc3 hqa
  have h4 : 0 <= B4 * a * a * a * a := by
    have heq : B4 * a * a * a * a = B4 * (a * a * a * a) := by simp only [Int.mul_assoc]
    rw [heq]
    exact Int.mul_nonneg (by decide) (int_pow4_nonneg a)
  by_cases ha0 : a = 0
  · subst ha0
    have hq4 : 0 < q * q * q * q := int_pow4_pos_of_pos hq
    have h0p : 0 < B0 * ((q - 0) * (q - 0) * (q - 0) * (q - 0)) := by
      have hs : q - 0 = q := by omega
      rw [hs]
      exact Int.mul_pos (by decide) hq4
    omega
  · have hapos : 0 < a := by omega
    have ha4 : 0 < a * a * a * a := int_pow4_pos_of_pos hapos
    have h4p : 0 < B4 * a * a * a * a := by
      have heq : B4 * a * a * a * a = B4 * (a * a * a * a) := by simp only [Int.mul_assoc]
      rw [heq]
      exact Int.mul_pos (by decide) ha4
    omega

/-- Theorem 6 (Exact cylinder scaling identity at h_n = (c0*sqrt(n) - 1)/(n-1)):
    When (n - 1) * h_num = M - 1, we have (n - 1) * (1 + (n - 2) * h_num) = (n - 2) * M + 1. -/
theorem cylinder_scaling_identity (n M h_num : Int) (hh : (n - 1) * h_num = M - 1) :
    (n - 1) * (1 + (n - 2) * h_num) = (n - 2) * M + 1 := by
  have h1 : (n - 1) * (1 + (n - 2) * h_num) = (n - 1) + (n - 2) * ((n - 1) * h_num) := by
    rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc, Int.mul_comm (n - 1) (n - 2), Int.mul_assoc]
  rw [h1, hh]
  simp only [Int.mul_sub, Int.mul_one]
  omega

/-- Theorem 7 (Exact monotone prefactor bound for all n >= 100):
    98 * (n - 1) <= 99 * (n - 2) for all n >= 100. -/
theorem monotone_prefactor_bound (n : Nat) (hn : 100 <= n) :
    98 * (n - 1) <= 99 * (n - 2) := by
  omega

#print axioms gamma_telescoping_strict
#print axioms sqrt_upper_bound_cleared
#print axioms radial_gauge_curvature_identity
#print axioms lemmaB_lhs_denominator_strict
#print axioms lemmaB_rhs_quad_strict
#print axioms lemmaB_rhs_contraction_strict
#print axioms region1_poly_strict_pos
#print axioms cylinder_scaling_identity
#print axioms monotone_prefactor_bound

end BusemannPettySurfaceArea
