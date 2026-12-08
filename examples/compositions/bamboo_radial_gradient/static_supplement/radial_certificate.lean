import Mathlib
noncomputable section
namespace BambooRadial
set_option maxHeartbeats 4000000
open MeasureTheory

def inner (R a b Ei d r : ℝ) := Ei + d*(r-R)^2/(a*(a+b))
def outer (R a b Ei d r : ℝ) := Ei+d-d*(R+a+b-r)^2/(b*(a+b))
def w1 (R a b : ℝ) := (4*R*a+8*R*b+3*a^2+9*a*b+5*b^2)/12
def w3 (R a b : ℝ) :=
  (20*R^3*a+40*R^3*b+45*R^2*a^2+135*R^2*a*b+75*R^2*b^2+
   36*R*a^3+144*R*a^2*b+156*R*a*b^2+54*R*b^3+
   10*a^4+50*a^3*b+80*a^2*b^2+55*a*b^3+14*b^4)/60

theorem weighted_polynomial_integral (c0 c1 c2 lo hi : ℝ) (k : ℕ) :
    (∫ r in lo..hi, (c0+c1*r+c2*r^2)*r^k) =
    c0*(hi^(k+1)-lo^(k+1))/(k+1)+
    c1*(hi^(k+2)-lo^(k+2))/(k+2)+
    c2*(hi^(k+3)-lo^(k+3))/(k+3) := by
  have h (n : ℕ) (c : ℝ) : IntervalIntegrable (fun r : ℝ => c*r^n) volume lo hi := by
    apply Continuous.intervalIntegrable
    fun_prop
  calc
    _ = ∫ r in lo..hi, (c0*r^k+c1*r^(k+1))+c2*r^(k+2) := by
      apply intervalIntegral.integral_congr
      intro r hr
      simp only [pow_add, pow_one]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add ((h k c0).add (h (k+1) c1)) (h (k+2) c2),
          intervalIntegral.integral_add (h k c0) (h (k+1) c1)]
      simp only [intervalIntegral.integral_const_mul, integral_pow]
      push_cast
      ring

theorem inner_polynomial (R a b Ei d r : ℝ) :
    inner R a b Ei d r =
    (Ei+d*R^2/(a*(a+b)))+(-2*d*R/(a*(a+b)))*r+(d/(a*(a+b)))*r^2 := by
  unfold inner
  ring

theorem outer_polynomial (R a b Ei d r : ℝ) :
    outer R a b Ei d r =
    (Ei+d-d*(R+a+b)^2/(b*(a+b)))+(2*d*(R+a+b)/(b*(a+b)))*r+(-d/(b*(a+b)))*r^2 := by
  unfold outer
  ring

theorem join_value (R a b Ei d : ℝ) (ha : 0<a) (hb : 0<b) :
    inner R a b Ei d (R+a) = outer R a b Ei d (R+a) := by
  unfold inner outer
  have hab : a+b ≠ 0 := ne_of_gt (add_pos ha hb)
  field_simp
  ring

theorem inner_derivative (R a b Ei d r : ℝ) :
    HasDerivAt (inner R a b Ei d) (2*d*(r-R)/(a*(a+b))) r := by
  convert (hasDerivAt_const r Ei).add
    (((((hasDerivAt_id r).sub_const R).pow 2).const_mul d).div_const (a*(a+b))) using 1 <;>
    (try simp only [inner, pow_one, id_eq]) <;> ring

theorem outer_derivative (R a b Ei d r : ℝ) :
    HasDerivAt (outer R a b Ei d) (2*d*(R+a+b-r)/(b*(a+b))) r := by
  convert (hasDerivAt_const r (Ei+d)).sub
    (((((hasDerivAt_id r).const_sub (R+a+b)).pow 2).const_mul d).div_const (b*(a+b))) using 1 <;>
    (try simp only [outer, pow_one, id_eq]) <;> ring

theorem join_derivative (R a b d : ℝ) (ha : 0<a) (hb : 0<b) :
    2*d*((R+a)-R)/(a*(a+b)) = 2*d*(R+a+b-(R+a))/(b*(a+b)) := by
  have hab : a+b ≠ 0 := ne_of_gt (add_pos ha hb)
  field_simp
  ring

theorem first_radial_moment (R a b Ei d : ℝ) (ha : 0<a) (hb : 0<b) :
    (∫ r in R..R+a, inner R a b Ei d r*r) +
    (∫ r in R+a..R+a+b, outer R a b Ei d r*r) =
    Ei*((R+a+b)^2-R^2)/2+d*w1 R a b := by
  simp_rw [inner_polynomial,outer_polynomial]
  simpa only [pow_one] using
    (show (∫ r in R..R+a, ((Ei+d*R^2/(a*(a+b)))+(-2*d*R/(a*(a+b)))*r+(d/(a*(a+b)))*r^2)*r^1) +
      (∫ r in R+a..R+a+b, ((Ei+d-d*(R+a+b)^2/(b*(a+b)))+(2*d*(R+a+b)/(b*(a+b)))*r+(-d/(b*(a+b)))*r^2)*r^1) =
      Ei*((R+a+b)^2-R^2)/2+d*w1 R a b from by
        rw [weighted_polynomial_integral,weighted_polynomial_integral]
        unfold w1
        have hab : a+b ≠ 0 := ne_of_gt (add_pos ha hb)
        norm_num
        field_simp
        ring)

theorem third_radial_moment (R a b Ei d : ℝ) (ha : 0<a) (hb : 0<b) :
    (∫ r in R..R+a, inner R a b Ei d r*r^3) +
    (∫ r in R+a..R+a+b, outer R a b Ei d r*r^3) =
    Ei*((R+a+b)^4-R^4)/4+d*w3 R a b := by
  simp_rw [inner_polynomial,outer_polynomial]
  rw [weighted_polynomial_integral,weighted_polynomial_integral]
  unfold w3
  have hab : a+b ≠ 0 := ne_of_gt (add_pos ha hb)
  norm_num
  field_simp
  ring

theorem area_geometry (R a b : ℝ) :
    (R+a+b)^2-R^2 = (a+b)*(2*R+a+b) := by ring

theorem fourth_geometry (R a b : ℝ) :
    (R+a+b)^4-R^4 = (a+b)*(2*R+a+b)*((R+a+b)^2+R^2) := by ring


def rigidity (R a b Ei d : ℝ) :=
  Real.pi*(Ei*((R+a+b)^4-R^4)/4+d*w3 R a b)
def matched (R a b Ei d : ℝ) :=
  (Ei+2*d*w1 R a b/((a+b)*(2*R+a+b)))*
  Real.pi*((a+b)*(2*R+a+b)*((R+a+b)^2+R^2))/4
def gain_polynomial (R a b : ℝ) :=
  20*R^2*a^2+60*R^2*a*b+20*R^2*b^2+
  22*R*a^3+88*R*a^2*b+72*R*a*b^2+18*R*b^3+
  5*a^4+25*a^3*b+30*a^2*b^2+15*a*b^3+3*b^4

theorem rigidity_difference (R a b Ei d : ℝ)
    (hR : 0≤R) (ha : 0<a) (hb : 0<b) :
    rigidity R a b Ei d - matched R a b Ei d =
    Real.pi*d*gain_polynomial R a b/120 := by
  have hs : 0 < (a+b)*(2*R+a+b) := by positivity
  unfold rigidity matched w1 w3 gain_polynomial
  field_simp [ne_of_gt hs]
  ring

theorem gain_polynomial_positive (R a b : ℝ)
    (hR : 0≤R) (ha : 0<a) (hb : 0<b) :
    0 < gain_polynomial R a b := by
  unfold gain_polynomial
  positivity

theorem matched_positive (R a b Ei d : ℝ)
    (hR : 0≤R) (ha : 0<a) (hb : 0<b) (hE : 0<Ei) (hd : 0≤d) :
    0 < matched R a b Ei d := by
  unfold matched w1
  positivity

theorem efficiency_at_least_one (R a b Ei d : ℝ)
    (hR : 0≤R) (ha : 0<a) (hb : 0<b) (hE : 0<Ei) (hd : 0≤d) :
    1 ≤ rigidity R a b Ei d / matched R a b Ei d := by
  have hm := matched_positive R a b Ei d hR ha hb hE hd
  apply (le_div_iff₀ hm).2
  have hg := rigidity_difference R a b Ei d hR ha hb
  have hp := gain_polynomial_positive R a b hR ha hb
  have hn : 0 ≤ Real.pi*d*gain_polynomial R a b/120 := by positivity
  nlinarith

theorem efficiency_strict_gain (R a b Ei d : ℝ)
    (hR : 0≤R) (ha : 0<a) (hb : 0<b) (hE : 0<Ei) (hd : 0<d) :
    1 < rigidity R a b Ei d / matched R a b Ei d := by
  have hm := matched_positive R a b Ei d hR ha hb hE (le_of_lt hd)
  apply (lt_div_iff hm).2
  have hg := rigidity_difference R a b Ei d hR ha hb
  have hp := gain_polynomial_positive R a b hR ha hb
  have hn : 0 < Real.pi*d*gain_polynomial R a b/120 := by positivity
  nlinarith

theorem efficiency_homogeneous (R a b Ei : ℝ)
    (hR : 0≤R) (ha : 0<a) (hb : 0<b) (hE : 0<Ei) :
    rigidity R a b Ei 0 / matched R a b Ei 0 = 1 := by
  have hm := matched_positive R a b Ei 0 hR ha hb hE (by norm_num)
  have hg := rigidity_difference R a b Ei 0 hR ha hb
  have he : rigidity R a b Ei 0 = matched R a b Ei 0 := by
    apply sub_eq_zero.mp
    simpa using hg
  rw [he,div_self (ne_of_gt hm)]

end BambooRadial

noncomputable section
namespace LeanStaticComposition
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
@[ext] structure O0 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
@[ext] structure O1 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
@[ext] structure O2 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  c5 : ℝ
  c6 : ℝ
  c7 : ℝ
  c8 : ℝ
  c9 : ℝ
  c10 : ℝ
  c11 : ℝ
  c12 : ℝ
  c13 : ℝ
  c14 : ℝ
  c15 : ℝ
@[ext] structure O3 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  c5 : ℝ
  c6 : ℝ
  c7 : ℝ
  c8 : ℝ
  c9 : ℝ
  c10 : ℝ
  c11 : ℝ
  c12 : ℝ
  c13 : ℝ
  c14 : ℝ
  c15 : ℝ
  c16 : ℝ
  c17 : ℝ
  c18 : ℝ
  c19 : ℝ
  c20 : ℝ
  c21 : ℝ
@[ext] structure O4 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  c5 : ℝ
  c6 : ℝ
  c7 : ℝ
  c8 : ℝ
  c9 : ℝ
  c10 : ℝ
  c11 : ℝ
  c12 : ℝ
  c13 : ℝ
  c14 : ℝ
@[ext] structure O5 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  c5 : ℝ
  c6 : ℝ
  c7 : ℝ
  c8 : ℝ
  c9 : ℝ
  c10 : ℝ
  c11 : ℝ
  c12 : ℝ
  c13 : ℝ
  c14 : ℝ
  c15 : ℝ
  c16 : ℝ
  c17 : ℝ
  c18 : ℝ
  c19 : ℝ
  c20 : ℝ
  c21 : ℝ
  c22 : ℝ
  c23 : ℝ
@[ext] structure O6 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  c5 : ℝ
  c6 : ℝ
  c7 : ℝ
  c8 : ℝ
  c9 : ℝ
  c10 : ℝ
  c11 : ℝ
  c12 : ℝ
  c13 : ℝ
  c14 : ℝ
  c15 : ℝ
  c16 : ℝ
  c17 : ℝ
  c18 : ℝ
  c19 : ℝ
  c20 : ℝ
  c21 : ℝ
  c22 : ℝ
  c23 : ℝ
  c24 : ℝ
  c25 : ℝ
  c26 : ℝ
  c27 : ℝ
  c28 : ℝ
  c29 : ℝ
  c30 : ℝ
  c31 : ℝ
@[ext] structure O7 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  c5 : ℝ
def ValidParameters (p : O0) : Prop := (p.c0 ≥ (0 : ℝ)) ∧ (p.c1 ≥ (0 : ℝ)) ∧ (p.c2 ≥ (2 : ℝ)) ∧ (p.c2 ≤ (2 : ℝ)) ∧ (p.c0 > (0 : ℝ)) ∧ (p.c1 > (0 : ℝ)) ∧ (p.c2 = (2 : ℝ))
def ValidO1 (p : O0) (x : O1) : Prop := (x.c0 ≥ (0 : ℝ)) ∧ (x.c1 ≥ (0 : ℝ)) ∧ (x.c2 ≥ (0 : ℝ)) ∧ (x.c3 ≥ (0 : ℝ)) ∧ (x.c4 ≥ (0 : ℝ)) ∧ (x.c1 > x.c0) ∧ (x.c2 > x.c1) ∧ (x.c3 > (0 : ℝ)) ∧ (x.c4 ≥ x.c3)
def ValidO2 (p : O0) (x : O2) : Prop := (x.c0 ≥ (0 : ℝ)) ∧ (x.c1 ≥ (0 : ℝ)) ∧ (x.c2 ≥ (0 : ℝ)) ∧ (x.c3 ≥ (0 : ℝ)) ∧ (x.c4 ≥ (0 : ℝ)) ∧ (x.c5 ≥ (0 : ℝ)) ∧ (x.c6 ≥ (0 : ℝ)) ∧ (x.c7 ≥ (0 : ℝ)) ∧ (x.c8 ≥ (0 : ℝ)) ∧ (x.c9 ≥ (0 : ℝ)) ∧ (x.c10 ≥ (0 : ℝ)) ∧ (x.c11 ≥ (0 : ℝ)) ∧ (x.c12 ≥ (0 : ℝ)) ∧ (x.c13 ≥ (0 : ℝ)) ∧ (x.c14 ≥ (0 : ℝ)) ∧ (x.c15 ≥ (0 : ℝ)) ∧ (x.c1 > x.c0) ∧ (x.c2 > x.c1) ∧ (x.c3 > (0 : ℝ)) ∧ (x.c4 ≥ x.c3) ∧ (x.c5 = (x.c1 - x.c0)) ∧ (x.c6 = (x.c2 - x.c1)) ∧ (x.c7 = (x.c5 + x.c6)) ∧ (x.c5 > (0 : ℝ)) ∧ (x.c6 > (0 : ℝ)) ∧ (x.c7 > (0 : ℝ)) ∧ (x.c8 = (x.c4 - x.c3)) ∧ ((x.c7 * x.c9) = ((x.c6 * x.c3) + (x.c5 * x.c4))) ∧ (((x.c5 * x.c7) * x.c10) = x.c8) ∧ (((x.c6 * x.c7) * x.c11) = x.c8) ∧ (x.c9 = (x.c3 + (x.c10 * (x.c5 ^ (2 : ℕ))))) ∧ (x.c9 = (x.c4 - (x.c11 * (x.c6 ^ (2 : ℕ))))) ∧ ((x.c10 * x.c5) = (x.c11 * x.c6)) ∧ (x.c9 ≥ x.c3) ∧ (x.c9 ≤ x.c4) ∧ (((2 : ℝ) * x.c12) = x.c3) ∧ (((2 : ℝ) * x.c13) = x.c10) ∧ (((2 : ℝ) * x.c14) = x.c4) ∧ (((2 : ℝ) * x.c15) = x.c11)
def ValidO3 (p : O0) (x : O3) : Prop := (x.c0 ≥ (0 : ℝ)) ∧ (x.c1 ≥ (0 : ℝ)) ∧ (x.c2 ≥ (0 : ℝ)) ∧ (x.c3 ≥ (0 : ℝ)) ∧ (x.c4 ≥ (0 : ℝ)) ∧ (x.c5 ≥ (0 : ℝ)) ∧ (x.c6 ≥ (0 : ℝ)) ∧ (x.c7 ≥ (0 : ℝ)) ∧ (x.c8 ≥ (0 : ℝ)) ∧ (x.c9 ≥ (0 : ℝ)) ∧ (x.c10 ≥ (0 : ℝ)) ∧ (x.c11 ≥ (0 : ℝ)) ∧ (x.c12 ≥ (0 : ℝ)) ∧ (x.c13 ≥ (0 : ℝ)) ∧ (x.c14 ≥ (0 : ℝ)) ∧ (x.c15 ≥ (0 : ℝ)) ∧ (x.c16 ≥ (0 : ℝ)) ∧ (x.c17 ≥ (0 : ℝ)) ∧ (x.c18 ≥ (0 : ℝ)) ∧ (x.c19 ≥ (0 : ℝ)) ∧ (x.c20 ≥ (0 : ℝ)) ∧ (x.c21 ≥ (0 : ℝ)) ∧ (x.c1 > x.c0) ∧ (x.c2 > x.c1) ∧ (x.c3 > (0 : ℝ)) ∧ (x.c4 ≥ x.c3) ∧ (x.c5 = (x.c1 - x.c0)) ∧ (x.c6 = (x.c2 - x.c1)) ∧ (x.c7 = (x.c5 + x.c6)) ∧ (x.c5 > (0 : ℝ)) ∧ (x.c6 > (0 : ℝ)) ∧ (x.c7 > (0 : ℝ)) ∧ (x.c8 = (x.c4 - x.c3)) ∧ ((x.c7 * x.c9) = ((x.c6 * x.c3) + (x.c5 * x.c4))) ∧ (((x.c5 * x.c7) * x.c10) = x.c8) ∧ (((x.c6 * x.c7) * x.c11) = x.c8) ∧ (x.c9 = (x.c3 + (x.c10 * (x.c5 ^ (2 : ℕ))))) ∧ (x.c9 = (x.c4 - (x.c11 * (x.c6 ^ (2 : ℕ))))) ∧ ((x.c10 * x.c5) = (x.c11 * x.c6)) ∧ (x.c9 ≥ x.c3) ∧ (x.c9 ≤ x.c4) ∧ (((2 : ℝ) * x.c12) = x.c3) ∧ (((2 : ℝ) * x.c13) = x.c10) ∧ (((2 : ℝ) * x.c14) = x.c4) ∧ (((2 : ℝ) * x.c15) = x.c11) ∧ (((12 : ℝ) * x.c16) = ((((6 : ℝ) * x.c3) * ((x.c1 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ)))) + (x.c10 * ((((4 : ℝ) * x.c0) * (x.c5 ^ (3 : ℕ))) + ((3 : ℝ) * (x.c5 ^ (4 : ℕ))))))) ∧ (((12 : ℝ) * x.c17) = ((((6 : ℝ) * x.c4) * ((x.c2 ^ (2 : ℕ)) - (x.c1 ^ (2 : ℕ)))) - (x.c11 * ((((4 : ℝ) * x.c2) * (x.c6 ^ (3 : ℕ))) - ((3 : ℝ) * (x.c6 ^ (4 : ℕ))))))) ∧ (((60 : ℝ) * x.c18) = ((((15 : ℝ) * x.c3) * ((x.c1 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ)))) + (x.c10 * ((((((20 : ℝ) * (x.c0 ^ (3 : ℕ))) * (x.c5 ^ (3 : ℕ))) + (((45 : ℝ) * (x.c0 ^ (2 : ℕ))) * (x.c5 ^ (4 : ℕ)))) + (((36 : ℝ) * x.c0) * (x.c5 ^ (5 : ℕ)))) + ((10 : ℝ) * (x.c5 ^ (6 : ℕ))))))) ∧ (((60 : ℝ) * x.c19) = ((((15 : ℝ) * x.c4) * ((x.c2 ^ (4 : ℕ)) - (x.c1 ^ (4 : ℕ)))) - (x.c11 * ((((((20 : ℝ) * (x.c2 ^ (3 : ℕ))) * (x.c6 ^ (3 : ℕ))) - (((45 : ℝ) * (x.c2 ^ (2 : ℕ))) * (x.c6 ^ (4 : ℕ)))) + (((36 : ℝ) * x.c2) * (x.c6 ^ (5 : ℕ)))) - ((10 : ℝ) * (x.c6 ^ (6 : ℕ))))))) ∧ (((2 : ℝ) * x.c20) = x.c18) ∧ (((2 : ℝ) * x.c21) = x.c19) ∧ (x.c16 > (0 : ℝ)) ∧ (x.c17 > (0 : ℝ)) ∧ (x.c18 > (0 : ℝ)) ∧ (x.c19 > (0 : ℝ))
def ValidO4 (p : O0) (x : O4) : Prop := (x.c0 ≥ (0 : ℝ)) ∧ (x.c1 ≥ (0 : ℝ)) ∧ (x.c2 ≥ (0 : ℝ)) ∧ (x.c3 ≥ (0 : ℝ)) ∧ (x.c4 ≥ (0 : ℝ)) ∧ (x.c5 ≥ (0 : ℝ)) ∧ (x.c6 ≥ (0 : ℝ)) ∧ (x.c7 ≥ (0 : ℝ)) ∧ (x.c8 ≥ (0 : ℝ)) ∧ (x.c11 ≥ (0 : ℝ)) ∧ (x.c12 ≥ (0 : ℝ)) ∧ (x.c13 ≥ (0 : ℝ)) ∧ (x.c14 ≥ (0 : ℝ)) ∧ (x.c1 > x.c0) ∧ (x.c2 > x.c1) ∧ (x.c3 > (0 : ℝ)) ∧ (x.c4 ≥ x.c3) ∧ (x.c5 = (x.c1 - x.c0)) ∧ (x.c6 = (x.c2 - x.c1)) ∧ (x.c7 = (x.c5 + x.c6)) ∧ (x.c5 > (0 : ℝ)) ∧ (x.c6 > (0 : ℝ)) ∧ (x.c7 > (0 : ℝ)) ∧ (x.c8 = (x.c4 - x.c3)) ∧ (((12 : ℝ) * x.c9) = ((((((4 : ℝ) * x.c0) * (x.c5 ^ (2 : ℕ))) + ((3 : ℝ) * (x.c5 ^ (3 : ℕ)))) - (((4 : ℝ) * x.c2) * (x.c6 ^ (2 : ℕ)))) + ((3 : ℝ) * (x.c6 ^ (3 : ℕ))))) ∧ (((60 : ℝ) * x.c10) = ((((((((((20 : ℝ) * (x.c0 ^ (3 : ℕ))) * (x.c5 ^ (2 : ℕ))) + (((45 : ℝ) * (x.c0 ^ (2 : ℕ))) * (x.c5 ^ (3 : ℕ)))) + (((36 : ℝ) * x.c0) * (x.c5 ^ (4 : ℕ)))) + ((10 : ℝ) * (x.c5 ^ (5 : ℕ)))) - (((20 : ℝ) * (x.c2 ^ (3 : ℕ))) * (x.c6 ^ (2 : ℕ)))) + (((45 : ℝ) * (x.c2 ^ (2 : ℕ))) * (x.c6 ^ (3 : ℕ)))) - (((36 : ℝ) * x.c2) * (x.c6 ^ (4 : ℕ)))) + ((10 : ℝ) * (x.c6 ^ (5 : ℕ))))) ∧ ((((2 : ℝ) * x.c7) * x.c11) = ((x.c7 * ((x.c3 * ((x.c1 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ)))) + (x.c4 * ((x.c2 ^ (2 : ℕ)) - (x.c1 ^ (2 : ℕ)))))) + (((2 : ℝ) * x.c8) * x.c9))) ∧ ((((4 : ℝ) * x.c7) * x.c12) = ((x.c7 * ((x.c3 * ((x.c1 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ)))) + (x.c4 * ((x.c2 ^ (4 : ℕ)) - (x.c1 ^ (4 : ℕ)))))) + (((4 : ℝ) * x.c8) * x.c10))) ∧ (((2 : ℝ) * x.c13) = x.c12) ∧ (x.c14 = ((((((((((20 : ℝ) * (x.c0 ^ (2 : ℕ))) * ((((x.c5 ^ (3 : ℕ)) + (((4 : ℝ) * (x.c5 ^ (2 : ℕ))) * x.c6)) + (((4 : ℝ) * x.c5) * (x.c6 ^ (2 : ℕ)))) + (x.c6 ^ (3 : ℕ)))) + (x.c0 * ((((((22 : ℝ) * (x.c5 ^ (4 : ℕ))) + (((110 : ℝ) * (x.c5 ^ (3 : ℕ))) * x.c6)) + (((160 : ℝ) * (x.c5 ^ (2 : ℕ))) * (x.c6 ^ (2 : ℕ)))) + (((90 : ℝ) * x.c5) * (x.c6 ^ (3 : ℕ)))) + ((18 : ℝ) * (x.c6 ^ (4 : ℕ)))))) + ((5 : ℝ) * (x.c5 ^ (5 : ℕ)))) + (((30 : ℝ) * (x.c5 ^ (4 : ℕ))) * x.c6)) + (((55 : ℝ) * (x.c5 ^ (3 : ℕ))) * (x.c6 ^ (2 : ℕ)))) + (((45 : ℝ) * (x.c5 ^ (2 : ℕ))) * (x.c6 ^ (3 : ℕ)))) + (((18 : ℝ) * x.c5) * (x.c6 ^ (4 : ℕ)))) + ((3 : ℝ) * (x.c6 ^ (5 : ℕ))))) ∧ ((((60 : ℝ) * x.c7) * (((2 : ℝ) * x.c12) - (((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ))) * x.c11))) = (x.c8 * x.c14)) ∧ (x.c14 > (0 : ℝ)) ∧ (x.c11 > (0 : ℝ)) ∧ (x.c12 > (0 : ℝ)) ∧ (((2 : ℝ) * x.c11) ≥ (x.c3 * ((x.c2 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ))))) ∧ (((4 : ℝ) * x.c12) ≥ (x.c3 * ((x.c2 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ))))) ∧ (((2 : ℝ) * x.c12) ≥ (((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ))) * x.c11))
def ValidO5 (p : O0) (x : O5) : Prop := (x.c0 ≥ (0 : ℝ)) ∧ (x.c1 ≥ (0 : ℝ)) ∧ (x.c2 ≥ (0 : ℝ)) ∧ (x.c3 ≥ (0 : ℝ)) ∧ (x.c4 ≥ (0 : ℝ)) ∧ (x.c5 ≥ (0 : ℝ)) ∧ (x.c6 ≥ (0 : ℝ)) ∧ (x.c7 ≥ (0 : ℝ)) ∧ (x.c8 ≥ (0 : ℝ)) ∧ (x.c11 ≥ (0 : ℝ)) ∧ (x.c12 ≥ (0 : ℝ)) ∧ (x.c13 ≥ (0 : ℝ)) ∧ (x.c14 ≥ (0 : ℝ)) ∧ (x.c15 ≥ (0 : ℝ)) ∧ (x.c16 ≥ (0 : ℝ)) ∧ (x.c17 ≥ (0 : ℝ)) ∧ (x.c18 ≥ (0 : ℝ)) ∧ (x.c19 ≥ (0 : ℝ)) ∧ (x.c20 ≥ (0 : ℝ)) ∧ (x.c21 ≥ (0 : ℝ)) ∧ (x.c21 ≤ (0 : ℝ)) ∧ (x.c22 ≥ (0 : ℝ)) ∧ (x.c23 ≥ (0 : ℝ)) ∧ (x.c1 > x.c0) ∧ (x.c2 > x.c1) ∧ (x.c3 > (0 : ℝ)) ∧ (x.c4 ≥ x.c3) ∧ (x.c5 = (x.c1 - x.c0)) ∧ (x.c6 = (x.c2 - x.c1)) ∧ (x.c7 = (x.c5 + x.c6)) ∧ (x.c5 > (0 : ℝ)) ∧ (x.c6 > (0 : ℝ)) ∧ (x.c7 > (0 : ℝ)) ∧ (x.c8 = (x.c4 - x.c3)) ∧ (((12 : ℝ) * x.c9) = ((((((4 : ℝ) * x.c0) * (x.c5 ^ (2 : ℕ))) + ((3 : ℝ) * (x.c5 ^ (3 : ℕ)))) - (((4 : ℝ) * x.c2) * (x.c6 ^ (2 : ℕ)))) + ((3 : ℝ) * (x.c6 ^ (3 : ℕ))))) ∧ (((60 : ℝ) * x.c10) = ((((((((((20 : ℝ) * (x.c0 ^ (3 : ℕ))) * (x.c5 ^ (2 : ℕ))) + (((45 : ℝ) * (x.c0 ^ (2 : ℕ))) * (x.c5 ^ (3 : ℕ)))) + (((36 : ℝ) * x.c0) * (x.c5 ^ (4 : ℕ)))) + ((10 : ℝ) * (x.c5 ^ (5 : ℕ)))) - (((20 : ℝ) * (x.c2 ^ (3 : ℕ))) * (x.c6 ^ (2 : ℕ)))) + (((45 : ℝ) * (x.c2 ^ (2 : ℕ))) * (x.c6 ^ (3 : ℕ)))) - (((36 : ℝ) * x.c2) * (x.c6 ^ (4 : ℕ)))) + ((10 : ℝ) * (x.c6 ^ (5 : ℕ))))) ∧ ((((2 : ℝ) * x.c7) * x.c11) = ((x.c7 * ((x.c3 * ((x.c1 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ)))) + (x.c4 * ((x.c2 ^ (2 : ℕ)) - (x.c1 ^ (2 : ℕ)))))) + (((2 : ℝ) * x.c8) * x.c9))) ∧ ((((4 : ℝ) * x.c7) * x.c12) = ((x.c7 * ((x.c3 * ((x.c1 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ)))) + (x.c4 * ((x.c2 ^ (4 : ℕ)) - (x.c1 ^ (4 : ℕ)))))) + (((4 : ℝ) * x.c8) * x.c10))) ∧ (((2 : ℝ) * x.c13) = x.c12) ∧ (x.c14 = ((((((((((20 : ℝ) * (x.c0 ^ (2 : ℕ))) * ((((x.c5 ^ (3 : ℕ)) + (((4 : ℝ) * (x.c5 ^ (2 : ℕ))) * x.c6)) + (((4 : ℝ) * x.c5) * (x.c6 ^ (2 : ℕ)))) + (x.c6 ^ (3 : ℕ)))) + (x.c0 * ((((((22 : ℝ) * (x.c5 ^ (4 : ℕ))) + (((110 : ℝ) * (x.c5 ^ (3 : ℕ))) * x.c6)) + (((160 : ℝ) * (x.c5 ^ (2 : ℕ))) * (x.c6 ^ (2 : ℕ)))) + (((90 : ℝ) * x.c5) * (x.c6 ^ (3 : ℕ)))) + ((18 : ℝ) * (x.c6 ^ (4 : ℕ)))))) + ((5 : ℝ) * (x.c5 ^ (5 : ℕ)))) + (((30 : ℝ) * (x.c5 ^ (4 : ℕ))) * x.c6)) + (((55 : ℝ) * (x.c5 ^ (3 : ℕ))) * (x.c6 ^ (2 : ℕ)))) + (((45 : ℝ) * (x.c5 ^ (2 : ℕ))) * (x.c6 ^ (3 : ℕ)))) + (((18 : ℝ) * x.c5) * (x.c6 ^ (4 : ℕ)))) + ((3 : ℝ) * (x.c6 ^ (5 : ℕ))))) ∧ ((((60 : ℝ) * x.c7) * (((2 : ℝ) * x.c12) - (((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ))) * x.c11))) = (x.c8 * x.c14)) ∧ (x.c14 > (0 : ℝ)) ∧ (x.c11 > (0 : ℝ)) ∧ (x.c12 > (0 : ℝ)) ∧ (((2 : ℝ) * x.c11) ≥ (x.c3 * ((x.c2 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ))))) ∧ (((4 : ℝ) * x.c12) ≥ (x.c3 * ((x.c2 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ))))) ∧ (x.c15 = ((x.c2 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ)))) ∧ (x.c16 = ((x.c2 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ)))) ∧ (x.c17 = ((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ)))) ∧ (x.c16 = (x.c15 * x.c17)) ∧ (x.c15 > (0 : ℝ)) ∧ (x.c16 > (0 : ℝ)) ∧ (x.c17 > (0 : ℝ)) ∧ ((x.c18 * x.c15) = ((2 : ℝ) * x.c11)) ∧ (x.c18 ≥ x.c3) ∧ (x.c18 ≤ x.c4) ∧ (((4 : ℝ) * x.c19) = x.c16) ∧ (x.c19 > (0 : ℝ)) ∧ (x.c20 = ((2 : ℝ) * x.c11)) ∧ (x.c20 = (x.c18 * x.c15)) ∧ (x.c21 = (0 : ℝ)) ∧ (x.c22 = (x.c18 * x.c19)) ∧ (((2 : ℝ) * x.c22) = (x.c17 * x.c11)) ∧ (x.c22 > (0 : ℝ)) ∧ (((2 : ℝ) * x.c23) = x.c22) ∧ (x.c12 ≥ x.c22) ∧ (x.c13 ≥ x.c23)
def ValidO6 (p : O0) (x : O6) : Prop := (x.c0 ≥ (0 : ℝ)) ∧ (x.c1 ≥ (0 : ℝ)) ∧ (x.c2 ≥ (0 : ℝ)) ∧ (x.c3 ≥ (0 : ℝ)) ∧ (x.c4 ≥ (0 : ℝ)) ∧ (x.c5 ≥ (0 : ℝ)) ∧ (x.c6 ≥ (0 : ℝ)) ∧ (x.c7 ≥ (0 : ℝ)) ∧ (x.c8 ≥ (0 : ℝ)) ∧ (x.c11 ≥ (0 : ℝ)) ∧ (x.c12 ≥ (0 : ℝ)) ∧ (x.c13 ≥ (0 : ℝ)) ∧ (x.c14 ≥ (0 : ℝ)) ∧ (x.c15 ≥ (0 : ℝ)) ∧ (x.c16 ≥ (0 : ℝ)) ∧ (x.c17 ≥ (0 : ℝ)) ∧ (x.c18 ≥ (0 : ℝ)) ∧ (x.c19 ≥ (0 : ℝ)) ∧ (x.c20 ≥ (0 : ℝ)) ∧ (x.c21 ≥ (0 : ℝ)) ∧ (x.c21 ≤ (0 : ℝ)) ∧ (x.c22 ≥ (0 : ℝ)) ∧ (x.c23 ≥ (0 : ℝ)) ∧ (x.c24 ≥ (0 : ℝ)) ∧ (x.c25 ≥ (0 : ℝ)) ∧ (x.c26 ≥ (0 : ℝ)) ∧ (x.c27 ≥ (0 : ℝ)) ∧ (x.c28 ≥ (0 : ℝ)) ∧ (x.c29 ≥ (0 : ℝ)) ∧ (x.c30 ≥ (0 : ℝ)) ∧ (x.c31 ≥ (1 : ℝ)) ∧ (x.c1 > x.c0) ∧ (x.c2 > x.c1) ∧ (x.c3 > (0 : ℝ)) ∧ (x.c4 ≥ x.c3) ∧ (x.c5 = (x.c1 - x.c0)) ∧ (x.c6 = (x.c2 - x.c1)) ∧ (x.c7 = (x.c5 + x.c6)) ∧ (x.c5 > (0 : ℝ)) ∧ (x.c6 > (0 : ℝ)) ∧ (x.c7 > (0 : ℝ)) ∧ (x.c8 = (x.c4 - x.c3)) ∧ (((12 : ℝ) * x.c9) = ((((((4 : ℝ) * x.c0) * (x.c5 ^ (2 : ℕ))) + ((3 : ℝ) * (x.c5 ^ (3 : ℕ)))) - (((4 : ℝ) * x.c2) * (x.c6 ^ (2 : ℕ)))) + ((3 : ℝ) * (x.c6 ^ (3 : ℕ))))) ∧ (((60 : ℝ) * x.c10) = ((((((((((20 : ℝ) * (x.c0 ^ (3 : ℕ))) * (x.c5 ^ (2 : ℕ))) + (((45 : ℝ) * (x.c0 ^ (2 : ℕ))) * (x.c5 ^ (3 : ℕ)))) + (((36 : ℝ) * x.c0) * (x.c5 ^ (4 : ℕ)))) + ((10 : ℝ) * (x.c5 ^ (5 : ℕ)))) - (((20 : ℝ) * (x.c2 ^ (3 : ℕ))) * (x.c6 ^ (2 : ℕ)))) + (((45 : ℝ) * (x.c2 ^ (2 : ℕ))) * (x.c6 ^ (3 : ℕ)))) - (((36 : ℝ) * x.c2) * (x.c6 ^ (4 : ℕ)))) + ((10 : ℝ) * (x.c6 ^ (5 : ℕ))))) ∧ ((((2 : ℝ) * x.c7) * x.c11) = ((x.c7 * ((x.c3 * ((x.c1 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ)))) + (x.c4 * ((x.c2 ^ (2 : ℕ)) - (x.c1 ^ (2 : ℕ)))))) + (((2 : ℝ) * x.c8) * x.c9))) ∧ ((((4 : ℝ) * x.c7) * x.c12) = ((x.c7 * ((x.c3 * ((x.c1 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ)))) + (x.c4 * ((x.c2 ^ (4 : ℕ)) - (x.c1 ^ (4 : ℕ)))))) + (((4 : ℝ) * x.c8) * x.c10))) ∧ (((2 : ℝ) * x.c13) = x.c12) ∧ (x.c14 = ((((((((((20 : ℝ) * (x.c0 ^ (2 : ℕ))) * ((((x.c5 ^ (3 : ℕ)) + (((4 : ℝ) * (x.c5 ^ (2 : ℕ))) * x.c6)) + (((4 : ℝ) * x.c5) * (x.c6 ^ (2 : ℕ)))) + (x.c6 ^ (3 : ℕ)))) + (x.c0 * ((((((22 : ℝ) * (x.c5 ^ (4 : ℕ))) + (((110 : ℝ) * (x.c5 ^ (3 : ℕ))) * x.c6)) + (((160 : ℝ) * (x.c5 ^ (2 : ℕ))) * (x.c6 ^ (2 : ℕ)))) + (((90 : ℝ) * x.c5) * (x.c6 ^ (3 : ℕ)))) + ((18 : ℝ) * (x.c6 ^ (4 : ℕ)))))) + ((5 : ℝ) * (x.c5 ^ (5 : ℕ)))) + (((30 : ℝ) * (x.c5 ^ (4 : ℕ))) * x.c6)) + (((55 : ℝ) * (x.c5 ^ (3 : ℕ))) * (x.c6 ^ (2 : ℕ)))) + (((45 : ℝ) * (x.c5 ^ (2 : ℕ))) * (x.c6 ^ (3 : ℕ)))) + (((18 : ℝ) * x.c5) * (x.c6 ^ (4 : ℕ)))) + ((3 : ℝ) * (x.c6 ^ (5 : ℕ))))) ∧ ((((60 : ℝ) * x.c7) * (((2 : ℝ) * x.c12) - (((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ))) * x.c11))) = (x.c8 * x.c14)) ∧ (x.c14 > (0 : ℝ)) ∧ (x.c11 > (0 : ℝ)) ∧ (x.c12 > (0 : ℝ)) ∧ (((2 : ℝ) * x.c11) ≥ (x.c3 * ((x.c2 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ))))) ∧ (((4 : ℝ) * x.c12) ≥ (x.c3 * ((x.c2 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ))))) ∧ (x.c15 = ((x.c2 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ)))) ∧ (x.c16 = ((x.c2 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ)))) ∧ (x.c17 = ((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ)))) ∧ (x.c16 = (x.c15 * x.c17)) ∧ (x.c15 > (0 : ℝ)) ∧ (x.c16 > (0 : ℝ)) ∧ (x.c17 > (0 : ℝ)) ∧ ((x.c18 * x.c15) = ((2 : ℝ) * x.c11)) ∧ (x.c18 ≥ x.c3) ∧ (x.c18 ≤ x.c4) ∧ (((4 : ℝ) * x.c19) = x.c16) ∧ (x.c19 > (0 : ℝ)) ∧ (x.c20 = ((2 : ℝ) * x.c11)) ∧ (x.c20 = (x.c18 * x.c15)) ∧ (x.c21 = (0 : ℝ)) ∧ (x.c22 = (x.c18 * x.c19)) ∧ (((2 : ℝ) * x.c22) = (x.c17 * x.c11)) ∧ (x.c22 > (0 : ℝ)) ∧ (((2 : ℝ) * x.c23) = x.c22) ∧ (x.c12 ≥ x.c22) ∧ (x.c13 ≥ x.c23) ∧ ((p.c1 * x.c24) = (1 : ℝ)) ∧ (x.c24 > (0 : ℝ)) ∧ ((x.c12 * x.c25) = (x.c24 * (p.c0 ^ (3 : ℕ)))) ∧ ((x.c22 * x.c26) = (x.c24 * (p.c0 ^ (3 : ℕ)))) ∧ (x.c25 > (0 : ℝ)) ∧ (x.c26 > (0 : ℝ)) ∧ (((2 : ℝ) * x.c27) = x.c25) ∧ (((2 : ℝ) * x.c28) = x.c26) ∧ (((p.c0 ^ (3 : ℕ)) * x.c29) = (p.c1 * x.c12)) ∧ (((p.c0 ^ (3 : ℕ)) * x.c30) = (p.c1 * x.c22)) ∧ (x.c29 > (0 : ℝ)) ∧ (x.c30 > (0 : ℝ)) ∧ ((x.c29 * x.c25) = (1 : ℝ)) ∧ ((x.c30 * x.c26) = (1 : ℝ)) ∧ ((x.c31 * x.c22) = x.c12) ∧ ((x.c31 * x.c30) = x.c29) ∧ (x.c29 ≥ x.c30)
def ValidO7 (p : O0) (x : O7) : Prop := (x.c0 ≥ (0 : ℝ)) ∧ (x.c1 ≥ (0 : ℝ)) ∧ (x.c2 ≥ (0 : ℝ)) ∧ (x.c3 ≥ (0 : ℝ)) ∧ (x.c4 ≥ (1 : ℝ)) ∧ (x.c5 ≥ (0 : ℝ)) ∧ (x.c0 > (0 : ℝ)) ∧ (x.c1 > (0 : ℝ)) ∧ (x.c2 > (0 : ℝ)) ∧ (x.c3 > (0 : ℝ)) ∧ (x.c5 > (0 : ℝ)) ∧ (x.c2 = (x.c4 * x.c3)) ∧ (((p.c0 ^ (3 : ℕ)) * x.c5) = (p.c1 * x.c2))
def map_0 (p : O0) (x : O1) : O2 := ⟨x.c0, x.c1, x.c2, x.c3, x.c4, (x.c1 - x.c0), (x.c2 - x.c1), (x.c2 - x.c0), (x.c4 - x.c3), ((((x.c2 - x.c1) * x.c3) + ((x.c1 - x.c0) * x.c4)) / (x.c2 - x.c0)), ((x.c4 - x.c3) / ((x.c1 - x.c0) * (x.c2 - x.c0))), ((x.c4 - x.c3) / ((x.c2 - x.c1) * (x.c2 - x.c0))), (x.c3 / (2 : ℝ)), ((x.c4 - x.c3) / (((2 : ℝ) * (x.c1 - x.c0)) * (x.c2 - x.c0))), (x.c4 / (2 : ℝ)), ((x.c4 - x.c3) / (((2 : ℝ) * (x.c2 - x.c1)) * (x.c2 - x.c0)))⟩
def map_1 (p : O0) (x : O2) : O3 := ⟨x.c0, x.c1, x.c2, x.c3, x.c4, x.c5, x.c6, x.c7, x.c8, x.c9, x.c10, x.c11, x.c12, x.c13, x.c14, x.c15, ((x.c3 * ((x.c0 * x.c5) + ((x.c5 ^ (2 : ℕ)) / (2 : ℝ)))) + (x.c10 * (((x.c0 * (x.c5 ^ (3 : ℕ))) / (3 : ℝ)) + ((x.c5 ^ (4 : ℕ)) / (4 : ℝ))))), ((x.c9 * ((x.c1 * x.c6) + ((x.c6 ^ (2 : ℕ)) / (2 : ℝ)))) + (x.c11 * (((((2 : ℝ) * x.c1) * (x.c6 ^ (3 : ℕ))) / (3 : ℝ)) + (((5 : ℝ) * (x.c6 ^ (4 : ℕ))) / (12 : ℝ))))), ((x.c3 * (((((x.c0 ^ (3 : ℕ)) * x.c5) + ((((3 : ℝ) * (x.c0 ^ (2 : ℕ))) * (x.c5 ^ (2 : ℕ))) / (2 : ℝ))) + (x.c0 * (x.c5 ^ (3 : ℕ)))) + ((x.c5 ^ (4 : ℕ)) / (4 : ℝ)))) + (x.c10 * ((((((x.c0 ^ (3 : ℕ)) * (x.c5 ^ (3 : ℕ))) / (3 : ℝ)) + ((((3 : ℝ) * (x.c0 ^ (2 : ℕ))) * (x.c5 ^ (4 : ℕ))) / (4 : ℝ))) + ((((3 : ℝ) * x.c0) * (x.c5 ^ (5 : ℕ))) / (5 : ℝ))) + ((x.c5 ^ (6 : ℕ)) / (6 : ℝ))))), ((x.c9 * (((((x.c1 ^ (3 : ℕ)) * x.c6) + ((((3 : ℝ) * (x.c1 ^ (2 : ℕ))) * (x.c6 ^ (2 : ℕ))) / (2 : ℝ))) + (x.c1 * (x.c6 ^ (3 : ℕ)))) + ((x.c6 ^ (4 : ℕ)) / (4 : ℝ)))) + (x.c11 * (((((((2 : ℝ) * (x.c1 ^ (3 : ℕ))) * (x.c6 ^ (3 : ℕ))) / (3 : ℝ)) + ((((5 : ℝ) * (x.c1 ^ (2 : ℕ))) * (x.c6 ^ (4 : ℕ))) / (4 : ℝ))) + ((((9 : ℝ) * x.c1) * (x.c6 ^ (5 : ℕ))) / (10 : ℝ))) + (((7 : ℝ) * (x.c6 ^ (6 : ℕ))) / (30 : ℝ))))), ((x.c12 * (((((x.c0 ^ (3 : ℕ)) * x.c5) + ((((3 : ℝ) * (x.c0 ^ (2 : ℕ))) * (x.c5 ^ (2 : ℕ))) / (2 : ℝ))) + (x.c0 * (x.c5 ^ (3 : ℕ)))) + ((x.c5 ^ (4 : ℕ)) / (4 : ℝ)))) + (x.c13 * ((((((x.c0 ^ (3 : ℕ)) * (x.c5 ^ (3 : ℕ))) / (3 : ℝ)) + ((((3 : ℝ) * (x.c0 ^ (2 : ℕ))) * (x.c5 ^ (4 : ℕ))) / (4 : ℝ))) + ((((3 : ℝ) * x.c0) * (x.c5 ^ (5 : ℕ))) / (5 : ℝ))) + ((x.c5 ^ (6 : ℕ)) / (6 : ℝ))))), (((x.c14 - (x.c15 * (x.c6 ^ (2 : ℕ)))) * (((((x.c1 ^ (3 : ℕ)) * x.c6) + ((((3 : ℝ) * (x.c1 ^ (2 : ℕ))) * (x.c6 ^ (2 : ℕ))) / (2 : ℝ))) + (x.c1 * (x.c6 ^ (3 : ℕ)))) + ((x.c6 ^ (4 : ℕ)) / (4 : ℝ)))) + (x.c15 * (((((((2 : ℝ) * (x.c1 ^ (3 : ℕ))) * (x.c6 ^ (3 : ℕ))) / (3 : ℝ)) + ((((5 : ℝ) * (x.c1 ^ (2 : ℕ))) * (x.c6 ^ (4 : ℕ))) / (4 : ℝ))) + ((((9 : ℝ) * x.c1) * (x.c6 ^ (5 : ℕ))) / (10 : ℝ))) + (((7 : ℝ) * (x.c6 ^ (6 : ℕ))) / (30 : ℝ)))))⟩
def map_2 (p : O0) (x : O3) : O4 := ⟨x.c0, x.c1, x.c2, x.c3, x.c4, x.c5, x.c6, x.c7, x.c8, (((((x.c0 * (x.c5 ^ (2 : ℕ))) / (3 : ℝ)) + ((x.c5 ^ (3 : ℕ)) / (4 : ℝ))) - ((x.c2 * (x.c6 ^ (2 : ℕ))) / (3 : ℝ))) + ((x.c6 ^ (3 : ℕ)) / (4 : ℝ))), ((((((((((x.c0 ^ (3 : ℕ)) * (x.c5 ^ (2 : ℕ))) / (3 : ℝ)) + ((((3 : ℝ) * (x.c0 ^ (2 : ℕ))) * (x.c5 ^ (3 : ℕ))) / (4 : ℝ))) + ((((3 : ℝ) * x.c0) * (x.c5 ^ (4 : ℕ))) / (5 : ℝ))) + ((x.c5 ^ (5 : ℕ)) / (6 : ℝ))) - (((x.c2 ^ (3 : ℕ)) * (x.c6 ^ (2 : ℕ))) / (3 : ℝ))) + ((((3 : ℝ) * (x.c2 ^ (2 : ℕ))) * (x.c6 ^ (3 : ℕ))) / (4 : ℝ))) - ((((3 : ℝ) * x.c2) * (x.c6 ^ (4 : ℕ))) / (5 : ℝ))) + ((x.c6 ^ (5 : ℕ)) / (6 : ℝ))), (x.c16 + x.c17), (x.c18 + x.c19), (x.c20 + x.c21), ((((((((((20 : ℝ) * (x.c0 ^ (2 : ℕ))) * ((((x.c5 ^ (3 : ℕ)) + (((4 : ℝ) * (x.c5 ^ (2 : ℕ))) * x.c6)) + (((4 : ℝ) * x.c5) * (x.c6 ^ (2 : ℕ)))) + (x.c6 ^ (3 : ℕ)))) + (x.c0 * ((((((22 : ℝ) * (x.c5 ^ (4 : ℕ))) + (((110 : ℝ) * (x.c5 ^ (3 : ℕ))) * x.c6)) + (((160 : ℝ) * (x.c5 ^ (2 : ℕ))) * (x.c6 ^ (2 : ℕ)))) + (((90 : ℝ) * x.c5) * (x.c6 ^ (3 : ℕ)))) + ((18 : ℝ) * (x.c6 ^ (4 : ℕ)))))) + ((5 : ℝ) * (x.c5 ^ (5 : ℕ)))) + (((30 : ℝ) * (x.c5 ^ (4 : ℕ))) * x.c6)) + (((55 : ℝ) * (x.c5 ^ (3 : ℕ))) * (x.c6 ^ (2 : ℕ)))) + (((45 : ℝ) * (x.c5 ^ (2 : ℕ))) * (x.c6 ^ (3 : ℕ)))) + (((18 : ℝ) * x.c5) * (x.c6 ^ (4 : ℕ)))) + ((3 : ℝ) * (x.c6 ^ (5 : ℕ))))⟩
def map_3 (p : O0) (x : O4) : O5 := ⟨x.c0, x.c1, x.c2, x.c3, x.c4, x.c5, x.c6, x.c7, x.c8, x.c9, x.c10, x.c11, x.c12, x.c13, x.c14, (x.c7 * (x.c2 + x.c0)), ((x.c7 * (x.c2 + x.c0)) * ((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ)))), ((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ))), (((2 : ℝ) * x.c11) / (x.c7 * (x.c2 + x.c0))), (((x.c7 * (x.c2 + x.c0)) * ((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ)))) / (4 : ℝ)), ((2 : ℝ) * x.c11), (((0 : ℝ) * x.c2) * x.c11), ((((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ))) * x.c11) / (2 : ℝ)), ((((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ))) * x.c11) / (4 : ℝ))⟩
def map_4 (p : O0) (x : O5) : O6 := ⟨x.c0, x.c1, x.c2, x.c3, x.c4, x.c5, x.c6, x.c7, x.c8, x.c9, x.c10, x.c11, x.c12, x.c13, x.c14, x.c15, x.c16, x.c17, x.c18, x.c19, x.c20, x.c21, x.c22, x.c23, ((1 : ℝ) / p.c1), ((p.c0 ^ (3 : ℕ)) / (p.c1 * x.c12)), ((p.c0 ^ (3 : ℕ)) / (p.c1 * x.c22)), ((p.c0 ^ (3 : ℕ)) / (((2 : ℝ) * p.c1) * x.c12)), ((p.c0 ^ (3 : ℕ)) / (((2 : ℝ) * p.c1) * x.c22)), ((p.c1 * x.c12) / (p.c0 ^ (3 : ℕ))), ((p.c1 * x.c22) / (p.c0 ^ (3 : ℕ))), ((1 : ℝ) + ((x.c8 * x.c14) / ((((60 : ℝ) * x.c7) * x.c17) * x.c11)))⟩
def map_5 (p : O0) (x : O6) : O7 := ⟨x.c18, x.c12, (Real.pi * x.c12), (Real.pi * x.c22), x.c31, (Real.pi * x.c29)⟩
def Candidate (p : O0) (x : O1) : O7 := (map_5 p (map_4 p (map_3 p (map_2 p (map_1 p (map_0 p x))))))
def FrozenReference (p : O0) (x : O1) : O7 := ⟨(((2 : ℝ) * ((((x.c3 * ((x.c1 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ)))) / (2 : ℝ)) + ((x.c4 * ((x.c2 ^ (2 : ℕ)) - (x.c1 ^ (2 : ℕ)))) / (2 : ℝ))) + (((x.c4 - x.c3) / (x.c2 - x.c0)) * (((((x.c0 * ((x.c1 - x.c0) ^ (2 : ℕ))) / (3 : ℝ)) + (((x.c1 - x.c0) ^ (3 : ℕ)) / (4 : ℝ))) - ((x.c2 * ((x.c2 - x.c1) ^ (2 : ℕ))) / (3 : ℝ))) + (((x.c2 - x.c1) ^ (3 : ℕ)) / (4 : ℝ)))))) / ((x.c2 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ)))), ((((x.c3 * ((x.c1 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ)))) / (4 : ℝ)) + ((x.c4 * ((x.c2 ^ (4 : ℕ)) - (x.c1 ^ (4 : ℕ)))) / (4 : ℝ))) + (((x.c4 - x.c3) / (x.c2 - x.c0)) * ((((((((((x.c0 ^ (3 : ℕ)) * ((x.c1 - x.c0) ^ (2 : ℕ))) / (3 : ℝ)) + ((((3 : ℝ) * (x.c0 ^ (2 : ℕ))) * ((x.c1 - x.c0) ^ (3 : ℕ))) / (4 : ℝ))) + ((((3 : ℝ) * x.c0) * ((x.c1 - x.c0) ^ (4 : ℕ))) / (5 : ℝ))) + (((x.c1 - x.c0) ^ (5 : ℕ)) / (6 : ℝ))) - (((x.c2 ^ (3 : ℕ)) * ((x.c2 - x.c1) ^ (2 : ℕ))) / (3 : ℝ))) + ((((3 : ℝ) * (x.c2 ^ (2 : ℕ))) * ((x.c2 - x.c1) ^ (3 : ℕ))) / (4 : ℝ))) - ((((3 : ℝ) * x.c2) * ((x.c2 - x.c1) ^ (4 : ℕ))) / (5 : ℝ))) + (((x.c2 - x.c1) ^ (5 : ℕ)) / (6 : ℝ))))), (Real.pi * ((((x.c3 * ((x.c1 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ)))) / (4 : ℝ)) + ((x.c4 * ((x.c2 ^ (4 : ℕ)) - (x.c1 ^ (4 : ℕ)))) / (4 : ℝ))) + (((x.c4 - x.c3) / (x.c2 - x.c0)) * ((((((((((x.c0 ^ (3 : ℕ)) * ((x.c1 - x.c0) ^ (2 : ℕ))) / (3 : ℝ)) + ((((3 : ℝ) * (x.c0 ^ (2 : ℕ))) * ((x.c1 - x.c0) ^ (3 : ℕ))) / (4 : ℝ))) + ((((3 : ℝ) * x.c0) * ((x.c1 - x.c0) ^ (4 : ℕ))) / (5 : ℝ))) + (((x.c1 - x.c0) ^ (5 : ℕ)) / (6 : ℝ))) - (((x.c2 ^ (3 : ℕ)) * ((x.c2 - x.c1) ^ (2 : ℕ))) / (3 : ℝ))) + ((((3 : ℝ) * (x.c2 ^ (2 : ℕ))) * ((x.c2 - x.c1) ^ (3 : ℕ))) / (4 : ℝ))) - ((((3 : ℝ) * x.c2) * ((x.c2 - x.c1) ^ (4 : ℕ))) / (5 : ℝ))) + (((x.c2 - x.c1) ^ (5 : ℕ)) / (6 : ℝ)))))), (((Real.pi * ((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ)))) * ((((x.c3 * ((x.c1 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ)))) / (2 : ℝ)) + ((x.c4 * ((x.c2 ^ (2 : ℕ)) - (x.c1 ^ (2 : ℕ)))) / (2 : ℝ))) + (((x.c4 - x.c3) / (x.c2 - x.c0)) * (((((x.c0 * ((x.c1 - x.c0) ^ (2 : ℕ))) / (3 : ℝ)) + (((x.c1 - x.c0) ^ (3 : ℕ)) / (4 : ℝ))) - ((x.c2 * ((x.c2 - x.c1) ^ (2 : ℕ))) / (3 : ℝ))) + (((x.c2 - x.c1) ^ (3 : ℕ)) / (4 : ℝ)))))) / (2 : ℝ)), (((2 : ℝ) * ((((x.c3 * ((x.c1 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ)))) / (4 : ℝ)) + ((x.c4 * ((x.c2 ^ (4 : ℕ)) - (x.c1 ^ (4 : ℕ)))) / (4 : ℝ))) + (((x.c4 - x.c3) / (x.c2 - x.c0)) * ((((((((((x.c0 ^ (3 : ℕ)) * ((x.c1 - x.c0) ^ (2 : ℕ))) / (3 : ℝ)) + ((((3 : ℝ) * (x.c0 ^ (2 : ℕ))) * ((x.c1 - x.c0) ^ (3 : ℕ))) / (4 : ℝ))) + ((((3 : ℝ) * x.c0) * ((x.c1 - x.c0) ^ (4 : ℕ))) / (5 : ℝ))) + (((x.c1 - x.c0) ^ (5 : ℕ)) / (6 : ℝ))) - (((x.c2 ^ (3 : ℕ)) * ((x.c2 - x.c1) ^ (2 : ℕ))) / (3 : ℝ))) + ((((3 : ℝ) * (x.c2 ^ (2 : ℕ))) * ((x.c2 - x.c1) ^ (3 : ℕ))) / (4 : ℝ))) - ((((3 : ℝ) * x.c2) * ((x.c2 - x.c1) ^ (4 : ℕ))) / (5 : ℝ))) + (((x.c2 - x.c1) ^ (5 : ℕ)) / (6 : ℝ)))))) / (((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ))) * ((((x.c3 * ((x.c1 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ)))) / (2 : ℝ)) + ((x.c4 * ((x.c2 ^ (2 : ℕ)) - (x.c1 ^ (2 : ℕ)))) / (2 : ℝ))) + (((x.c4 - x.c3) / (x.c2 - x.c0)) * (((((x.c0 * ((x.c1 - x.c0) ^ (2 : ℕ))) / (3 : ℝ)) + (((x.c1 - x.c0) ^ (3 : ℕ)) / (4 : ℝ))) - ((x.c2 * ((x.c2 - x.c1) ^ (2 : ℕ))) / (3 : ℝ))) + (((x.c2 - x.c1) ^ (3 : ℕ)) / (4 : ℝ))))))), (((p.c1 * Real.pi) * ((((x.c3 * ((x.c1 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ)))) / (4 : ℝ)) + ((x.c4 * ((x.c2 ^ (4 : ℕ)) - (x.c1 ^ (4 : ℕ)))) / (4 : ℝ))) + (((x.c4 - x.c3) / (x.c2 - x.c0)) * ((((((((((x.c0 ^ (3 : ℕ)) * ((x.c1 - x.c0) ^ (2 : ℕ))) / (3 : ℝ)) + ((((3 : ℝ) * (x.c0 ^ (2 : ℕ))) * ((x.c1 - x.c0) ^ (3 : ℕ))) / (4 : ℝ))) + ((((3 : ℝ) * x.c0) * ((x.c1 - x.c0) ^ (4 : ℕ))) / (5 : ℝ))) + (((x.c1 - x.c0) ^ (5 : ℕ)) / (6 : ℝ))) - (((x.c2 ^ (3 : ℕ)) * ((x.c2 - x.c1) ^ (2 : ℕ))) / (3 : ℝ))) + ((((3 : ℝ) * (x.c2 ^ (2 : ℕ))) * ((x.c2 - x.c1) ^ (3 : ℕ))) / (4 : ℝ))) - ((((3 : ℝ) * x.c2) * ((x.c2 - x.c1) ^ (4 : ℕ))) / (5 : ℝ))) + (((x.c2 - x.c1) ^ (5 : ℕ)) / (6 : ℝ)))))) / (p.c0 ^ (3 : ℕ)))⟩
end LeanStaticComposition

namespace BambooFresh
open LeanStaticComposition BambooRadial MeasureTheory
set_option maxHeartbeats 4000000

def controls (R a b Ei d : ℝ) : O1 := ⟨R,R+a,R+a+b,Ei,Ei+d⟩
def J1 (R a b Ei d : ℝ) := Ei*((R+a+b)^2-R^2)/2+d*w1 R a b
def J3 (R a b Ei d : ℝ) := Ei*((R+a+b)^4-R^4)/4+d*w3 R a b

theorem controls_valid (p : O0) (R a b Ei d : ℝ)
    (hR : 0≤R) (ha : 0<a) (hb : 0<b) (hE : 0<Ei) (hd : 0≤d) :
    ValidO1 p (controls R a b Ei d) := by
  dsimp [ValidO1,controls]
  constructor; exact hR
  constructor; linarith
  constructor; linarith
  constructor; exact le_of_lt hE
  constructor; linarith
  constructor; linarith
  constructor; linarith
  constructor; exact hE
  linarith

theorem source_parameterization (p : O0) (x : O1) (hx : ValidO1 p x) :
    controls x.c0 (x.c1-x.c0) (x.c2-x.c1) x.c3 (x.c4-x.c3) = x := by
  ext <;> dsimp [controls] <;> ring

theorem fresh_profile_inner (p : O0) (R a b Ei d r : ℝ) :
    (map_0 p (controls R a b Ei d)).c3+
      (map_0 p (controls R a b Ei d)).c10*(r-R)^2 =
    inner R a b Ei d r := by
  dsimp [map_0,controls,BambooRadial.inner]
  ring_nf

theorem fresh_profile_outer (p : O0) (R a b Ei d r : ℝ) :
    (map_0 p (controls R a b Ei d)).c4-
      (map_0 p (controls R a b Ei d)).c11*(R+a+b-r)^2 =
    outer R a b Ei d r := by
  dsimp [map_0,controls,outer]
  ring_nf

theorem fresh_mean (p : O0) (R a b Ei d : ℝ)
    (hR : 0≤R) (ha : 0<a) (hb : 0<b) :
    (FrozenReference p (controls R a b Ei d)).c0 =
      Ei+2*d*w1 R a b/((a+b)*(2*R+a+b)) := by
  have hs : a+b ≠ 0 := ne_of_gt (add_pos ha hb)
  have hg : (R+a+b)^2-R^2 = (a+b)*(2*R+a+b) := by ring
  have ht : 0 < 2*R+a+b := by positivity
  dsimp [FrozenReference,controls]
  simp only [show R+a-R=a by ring, show R+a+b-(R+a)=b by ring,
    show R+a+b-R=a+b by ring, show Ei+d-Ei=d by ring]
  rw [hg]
  unfold w1
  field_simp [hs,ne_of_gt ht]
  ring

theorem fresh_third (p : O0) (R a b Ei d : ℝ)
    (ha : 0<a) (hb : 0<b) :
    (FrozenReference p (controls R a b Ei d)).c1 = J3 R a b Ei d := by
  have hs : a+b ≠ 0 := ne_of_gt (add_pos ha hb)
  dsimp [FrozenReference,controls,J3]
  simp only [show R+a-R=a by ring, show R+a+b-(R+a)=b by ring,
    show R+a+b-R=a+b by ring, show Ei+d-Ei=d by ring]
  unfold w3
  field_simp [hs]
  ring

theorem fresh_rigidity (p : O0) (R a b Ei d : ℝ)
    (ha : 0<a) (hb : 0<b) :
    (FrozenReference p (controls R a b Ei d)).c2 = rigidity R a b Ei d := by
  change Real.pi*(FrozenReference p (controls R a b Ei d)).c1 = _
  rw [fresh_third p R a b Ei d ha hb]
  rfl

theorem fresh_comparator (p : O0) (R a b Ei d : ℝ)
    (hR : 0≤R) (ha : 0<a) (hb : 0<b) :
    (FrozenReference p (controls R a b Ei d)).c3 = matched R a b Ei d := by
  have hs : a+b ≠ 0 := ne_of_gt (add_pos ha hb)
  have ht : 0 < 2*R+a+b := by positivity
  dsimp [FrozenReference,controls,matched]
  simp only [show R+a-R=a by ring, show R+a+b-(R+a)=b by ring,
    show R+a+b-R=a+b by ring, show Ei+d-Ei=d by ring]
  unfold w1
  field_simp [hs,ne_of_gt ht]
  ring

theorem fresh_chi_ratio (p : O0) (x : O1) :
    (FrozenReference p x).c4 =
      (FrozenReference p x).c2/(FrozenReference p x).c3 := by
  have identity (A B R : ℝ) :
      2*A/(R*B) = (Real.pi*A)/(Real.pi*R*B/2) := by
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    calc
      _ = (Real.pi*Real.pi⁻¹)*(2*A*(B⁻¹*R⁻¹)) := by
        rw [mul_inv_cancel₀ Real.pi_ne_zero,one_mul]
      _ = _ := by ring
  dsimp [FrozenReference]
  exact identity _ _ _

theorem fresh_beam_stiffness (p : O0) (R a b Ei d : ℝ)
    (ha : 0<a) (hb : 0<b) :
    (FrozenReference p (controls R a b Ei d)).c5 =
      p.c1*rigidity R a b Ei d/p.c0^3 := by
  have h := fresh_rigidity p R a b Ei d ha hb
  calc
    _ = p.c1*(FrozenReference p (controls R a b Ei d)).c2/p.c0^3 := by
      dsimp [FrozenReference]
      ring
    _ = _ := by rw [h]

theorem fresh_integral_mean (p : O0) (R a b Ei d : ℝ)
    (hR : 0≤R) (ha : 0<a) (hb : 0<b) :
    (FrozenReference p (controls R a b Ei d)).c0 =
    2*((∫ r in R..R+a,inner R a b Ei d r*r)+
       (∫ r in R+a..R+a+b,outer R a b Ei d r*r))/((R+a+b)^2-R^2) := by
  rw [fresh_mean p R a b Ei d hR ha hb,first_radial_moment R a b Ei d ha hb,
    area_geometry]
  have hs : (a+b)*(2*R+a+b) ≠ 0 := ne_of_gt (by positivity)
  field_simp [hs]
  ring

theorem fresh_integral_rigidity (p : O0) (R a b Ei d : ℝ)
    (ha : 0<a) (hb : 0<b) :
    (FrozenReference p (controls R a b Ei d)).c2 =
    Real.pi*((∫ r in R..R+a,inner R a b Ei d r*r^3)+
       (∫ r in R+a..R+a+b,outer R a b Ei d r*r^3)) := by
  rw [fresh_rigidity p R a b Ei d ha hb,third_radial_moment R a b Ei d ha hb]
  rfl

theorem fresh_gain (p : O0) (R a b Ei d : ℝ)
    (hR : 0≤R) (ha : 0<a) (hb : 0<b) (hE : 0<Ei) (hd : 0≤d) :
    1 ≤ (FrozenReference p (controls R a b Ei d)).c4 := by
  rw [fresh_chi_ratio, fresh_rigidity p R a b Ei d ha hb,
      fresh_comparator p R a b Ei d hR ha hb]
  exact efficiency_at_least_one R a b Ei d hR ha hb hE hd

theorem fresh_strict_gain (p : O0) (R a b Ei d : ℝ)
    (hR : 0≤R) (ha : 0<a) (hb : 0<b) (hE : 0<Ei) (hd : 0<d) :
    1 < (FrozenReference p (controls R a b Ei d)).c4 := by
  rw [fresh_chi_ratio, fresh_rigidity p R a b Ei d ha hb,
      fresh_comparator p R a b Ei d hR ha hb]
  exact efficiency_strict_gain R a b Ei d hR ha hb hE hd

theorem fresh_homogeneous (p : O0) (R a b Ei : ℝ)
    (hR : 0≤R) (ha : 0<a) (hb : 0<b) (hE : 0<Ei) :
    (FrozenReference p (controls R a b Ei 0)).c4 = 1 := by
  rw [fresh_chi_ratio, fresh_rigidity p R a b Ei 0 ha hb,
      fresh_comparator p R a b Ei 0 hR ha hb]
  exact efficiency_homogeneous R a b Ei hR ha hb hE
end BambooFresh

#print axioms BambooRadial.inner
#print axioms BambooRadial.outer
#print axioms BambooRadial.w1
#print axioms BambooRadial.w3
#print axioms BambooRadial.weighted_polynomial_integral
#print axioms BambooRadial.inner_polynomial
#print axioms BambooRadial.outer_polynomial
#print axioms BambooRadial.join_value
#print axioms BambooRadial.inner_derivative
#print axioms BambooRadial.outer_derivative
#print axioms BambooRadial.join_derivative
#print axioms BambooRadial.first_radial_moment
#print axioms BambooRadial.third_radial_moment
#print axioms BambooRadial.area_geometry
#print axioms BambooRadial.fourth_geometry
#print axioms BambooRadial.rigidity
#print axioms BambooRadial.matched
#print axioms BambooRadial.gain_polynomial
#print axioms BambooRadial.rigidity_difference
#print axioms BambooRadial.gain_polynomial_positive
#print axioms BambooRadial.matched_positive
#print axioms BambooRadial.efficiency_at_least_one
#print axioms BambooRadial.efficiency_strict_gain
#print axioms BambooRadial.efficiency_homogeneous
#print axioms LeanStaticComposition.ValidParameters
#print axioms LeanStaticComposition.ValidO1
#print axioms LeanStaticComposition.ValidO2
#print axioms LeanStaticComposition.ValidO3
#print axioms LeanStaticComposition.ValidO4
#print axioms LeanStaticComposition.ValidO5
#print axioms LeanStaticComposition.ValidO6
#print axioms LeanStaticComposition.ValidO7
#print axioms LeanStaticComposition.map_0
#print axioms LeanStaticComposition.map_1
#print axioms LeanStaticComposition.map_2
#print axioms LeanStaticComposition.map_3
#print axioms LeanStaticComposition.map_4
#print axioms LeanStaticComposition.map_5
#print axioms LeanStaticComposition.Candidate
#print axioms LeanStaticComposition.FrozenReference
#print axioms BambooFresh.controls
#print axioms BambooFresh.J1
#print axioms BambooFresh.J3
#print axioms BambooFresh.controls_valid
#print axioms BambooFresh.source_parameterization
#print axioms BambooFresh.fresh_profile_inner
#print axioms BambooFresh.fresh_profile_outer
#print axioms BambooFresh.fresh_mean
#print axioms BambooFresh.fresh_third
#print axioms BambooFresh.fresh_rigidity
#print axioms BambooFresh.fresh_comparator
#print axioms BambooFresh.fresh_chi_ratio
#print axioms BambooFresh.fresh_beam_stiffness
#print axioms BambooFresh.fresh_integral_mean
#print axioms BambooFresh.fresh_integral_rigidity
#print axioms BambooFresh.fresh_gain
#print axioms BambooFresh.fresh_strict_gain
#print axioms BambooFresh.fresh_homogeneous
