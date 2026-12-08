import Mathlib


noncomputable section
open MeasureTheory Set
open scoped Interval
namespace Moulton

def diskIntegral (R : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..R, ∫ φ in (0 : ℝ)..(2 * Real.pi), f (ρ * Real.cos φ) * ρ

def area (R : ℝ) : ℝ := Real.pi * R ^ 2

def inertia (R : ℝ) : ℝ := Real.pi * R ^ 4 / 4

theorem disk_area (R : ℝ) : diskIntegral R (fun _ => 1) = area R := by
  simp only [diskIntegral, one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul]
  simp [area, integral_id]
  ring

theorem disk_first (R : ℝ) : diskIntegral R (fun x => x) = 0 := by
  unfold diskIntegral
  simp_rw [show ∀ ρ φ : ℝ, (ρ * Real.cos φ) * ρ = (ρ * ρ) * Real.cos φ by intros; ring]
  simp [intervalIntegral.integral_const_mul]

theorem disk_second (R : ℝ) : diskIntegral R (fun x => x ^ 2) = inertia R := by
  unfold diskIntegral
  simp_rw [show ∀ ρ φ : ℝ, (ρ * Real.cos φ) ^ 2 * ρ = ρ ^ 3 * (Real.cos φ) ^ 2 by intros; ring]
  simp only [intervalIntegral.integral_const_mul, integral_cos_sq, Real.sin_two_pi,
    Real.sin_zero, mul_zero, sub_zero, zero_add]
  simp only [mul_div_cancel_left₀ _ (show (2 : ℝ) ≠ 0 by norm_num)]
  rw [intervalIntegral.integral_mul_const]
  simp [inertia, integral_pow]
  ring

theorem disk_scale (R c : ℝ) (f : ℝ → ℝ) :
    diskIntegral R (fun x => c * f x) = c * diskIntegral R f := by
  simp only [diskIntegral, mul_assoc, intervalIntegral.integral_const_mul]

def localGrowth (b x : ℝ) : ℝ := -x * b

def stretch (R b : ℝ) : ℝ := 1 + diskIntegral R (localGrowth b) / area R

def curvature (R b : ℝ) : ℝ := -(diskIntegral R (fun x => x * localGrowth b x)) / inertia R

theorem stretch_affine (R b : ℝ) : stretch R b = 1 := by
  have h : localGrowth b = fun x => (-b) * x := by funext x; simp [localGrowth]; ring
  rw [stretch, h, disk_scale, disk_first]
  simp

theorem curvature_affine (R b : ℝ) (hR : R ≠ 0) : curvature R b = b := by
  have h : (fun x => x * localGrowth b x) = fun x => (-b) * x ^ 2 := by
    funext x; simp [localGrowth]; ring
  rw [curvature, h, disk_scale, disk_second]
  have hI : inertia R ≠ 0 := by unfold inertia; positivity
  field_simp


def delay (L U s : ℝ) : ℝ := (L - s) / U

def signal (L U Q η : ℝ) (e : ℝ → ℝ) (s t : ℝ) : ℝ :=
  η * Real.exp (-Q * delay L U s) * e (t - delay L U s)

def memory (β b0 : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  b0 + β * ∫ τ in (0 : ℝ)..t, q τ

theorem signal_tip (L U Q η : ℝ) (e : ℝ → ℝ) (t : ℝ) :
    signal L U Q η e L t = η * e t := by simp [signal, delay]

theorem signal_time (L U Q η s t de : ℝ) (e : ℝ → ℝ)
    (he : HasDerivAt e de (t - delay L U s)) :
    HasDerivAt (signal L U Q η e s)
      (η * Real.exp (-Q * delay L U s) * de) t := by
  convert (he.comp t ((hasDerivAt_id t).sub_const _)).const_mul (η * Real.exp (-Q * delay L U s)) using 1 <;> simp [signal, Function.comp_def]

theorem memory_initial (β b0 : ℝ) (q : ℝ → ℝ) : memory β b0 q 0 = b0 := by
  simp [memory]

theorem memory_evolves (β b0 t : ℝ) (q : ℝ → ℝ) (hq : Continuous q) :
    HasDerivAt (memory β b0 q) (β * q t) t := by
  exact ((intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable 0 t)
    hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt).const_mul β).const_add b0

theorem curvature_transports_dynamics (R β b0 t : ℝ) (hR : R ≠ 0)
    (q : ℝ → ℝ) (hq : Continuous q) :
    HasDerivAt (fun t => curvature R (memory β b0 q t)) (β * q t) t := by
  simpa only [curvature_affine _ _ hR] using memory_evolves β b0 t q hq

def angle (θ0 : ℝ) (k : ℝ → ℝ) (s : ℝ) : ℝ := θ0 + ∫ z in (0 : ℝ)..s, k z

def rodX (θ : ℝ → ℝ) (s : ℝ) : ℝ := ∫ z in (0 : ℝ)..s, Real.sin (θ z)

def rodZ (θ : ℝ → ℝ) (s : ℝ) : ℝ := ∫ z in (0 : ℝ)..s, Real.cos (θ z)

def transverseLight (px pz x z θ : ℝ) : ℝ :=
  ((px - x) * Real.cos θ - (pz - z) * Real.sin θ) /
    Real.sqrt ((px - x) ^ 2 + (pz - z) ^ 2)

theorem angle_spatial (θ0 s : ℝ) (k : ℝ → ℝ) (hk : Continuous k) :
    HasDerivAt (angle θ0 k) (k s) s := by
  exact (intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 0 s)
    hk.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt).const_add θ0

theorem rod_spatial (θ : ℝ → ℝ) (hθ : Continuous θ) (s : ℝ) :
    HasDerivAt (rodX θ) (Real.sin (θ s)) s ∧
    HasDerivAt (rodZ θ) (Real.cos (θ s)) s := by
  constructor
  · exact intervalIntegral.integral_hasDerivAt_right ((Real.continuous_sin.comp hθ).intervalIntegrable 0 s)
      (Real.continuous_sin.comp hθ).aestronglyMeasurable.stronglyMeasurableAtFilter
      (Real.continuous_sin.comp hθ).continuousAt
  · exact intervalIntegral.integral_hasDerivAt_right ((Real.continuous_cos.comp hθ).intervalIntegrable 0 s)
      (Real.continuous_cos.comp hθ).aestronglyMeasurable.stronglyMeasurableAtFilter
      (Real.continuous_cos.comp hθ).continuousAt

theorem rod_unit_tangent (θ : ℝ) : (Real.sin θ)^2 + (Real.cos θ)^2 = 1 := Real.sin_sq_add_cos_sq θ

structure Parameters where
  (L R U Q η β θ0 px pz : ℝ)
  b0 : ℝ → ℝ

structure History where
  e : ℝ → ℝ
  (q b k θ x z : ℝ → ℝ → ℝ)

def Components (p : Parameters) (h : History) (y : ℝ → ℝ) : Prop :=
  (∀ s t, h.q s t = signal p.L p.U p.Q p.η h.e s t) ∧
  (∀ s t, h.b s t = memory p.β (p.b0 s) (h.q s) t) ∧
  (∀ s t, h.k s t = curvature p.R (h.b s t)) ∧
  (∀ s t, h.θ s t = angle p.θ0 (fun s => h.k s t) s) ∧
  (∀ s t, h.x s t = rodX (fun s => h.θ s t) s) ∧
  (∀ s t, h.z s t = rodZ (fun s => h.θ s t) s) ∧
  (∀ t, h.e t = transverseLight p.px p.pz (h.x p.L t) (h.z p.L t) (h.θ p.L t)) ∧
  (∀ t, y t = h.θ p.L t)

def External (p : Parameters) (h : History) (y : ℝ → ℝ) : Prop :=
  (∀ s t, h.q s t = p.η * Real.exp (-p.Q * ((p.L-s)/p.U)) * h.e (t-(p.L-s)/p.U)) ∧
  (∀ s t, h.b s t = p.b0 s + p.β * ∫ τ in (0 : ℝ)..t, h.q s τ) ∧
  (∀ s t, h.k s t = h.b s t) ∧
  (∀ s t, h.θ s t = p.θ0 + ∫ z in (0 : ℝ)..s, h.b z t) ∧
  (∀ s t, h.x s t = ∫ z in (0 : ℝ)..s, Real.sin (h.θ z t)) ∧
  (∀ s t, h.z s t = ∫ z in (0 : ℝ)..s, Real.cos (h.θ z t)) ∧
  (∀ t, h.e t = ((p.px-h.x p.L t)*Real.cos (h.θ p.L t) -
    (p.pz-h.z p.L t)*Real.sin (h.θ p.L t)) /
    Real.sqrt ((p.px-h.x p.L t)^2+(p.pz-h.z p.L t)^2)) ∧
  (∀ t, y t = p.θ0 + ∫ s in (0 : ℝ)..p.L, h.b s t)

theorem assembled_iff_external (p : Parameters) (hR : p.R ≠ 0) (h : History) (y : ℝ → ℝ) :
    Components p h y ↔ External p h y := by
  simp only [Components, External, signal, delay, memory, curvature_affine _ _ hR,
    angle, rodX, rodZ, transverseLight]
  constructor
  · rintro ⟨hq,hb,hk,hθ,hx,hz,he,hy⟩
    have hkfun : h.k = h.b := by funext s t; exact hk s t
    refine ⟨hq,hb,hk,?_,hx,hz,he,?_⟩
    · simpa only [hkfun] using hθ
    · intro t; rw [hy t, hθ p.L t, hkfun]
  · rintro ⟨hq,hb,hk,hθ,hx,hz,he,hy⟩
    have hkfun : h.k = h.b := by funext s t; exact hk s t
    refine ⟨hq,hb,hk,?_,hx,hz,he,?_⟩
    · simpa only [hkfun] using hθ
    · intro t; rw [hy t, hθ p.L t]



theorem signal_space (L U Q η s t de : ℝ) (e : ℝ → ℝ)
    (he : HasDerivAt e de (t - delay L U s)) :
    HasDerivAt (fun x => signal L U Q η e x t)
      ((η * Real.exp (-Q * delay L U s) * (Q / U)) * e (t-delay L U s) +
        (η * Real.exp (-Q * delay L U s)) * (de / U)) s := by
  have hd : HasDerivAt (delay L U) (-1 / U) s := by
    simpa [delay] using (((hasDerivAt_const s L).sub (hasDerivAt_id s)).div_const U)
  have ha := ((hd.const_mul (-Q)).exp).const_mul η
  have he' := he.comp s (hd.const_sub t)
  convert ha.mul he' using 1 <;> dsimp [signal, Function.comp_def] <;> ring

theorem signal_transport_balance (L U Q η s t de : ℝ) (hU : U ≠ 0)
    (e : ℝ → ℝ) (he : HasDerivAt e de (t-delay L U s)) :
    deriv (signal L U Q η e s) t - U * deriv (fun s => signal L U Q η e s t) s =
      -Q * signal L U Q η e s t := by
  rw [(signal_time L U Q η s t de e he).deriv,
      (signal_space L U Q η s t de e he).deriv]
  unfold signal
  field_simp
  ring

theorem local_growth_evolves (β b0 x t : ℝ) (q : ℝ → ℝ) (hq : Continuous q) :
    HasDerivAt (fun t => localGrowth (memory β b0 q t) x) (β * (-x * q t)) t := by
  convert (memory_evolves β b0 t q hq).const_mul (-x) using 1 <;> dsimp [localGrowth] <;> ring

theorem affine_growth_positive (R b x : ℝ) (hx : |x| ≤ R) (hb : |b| * R < 1) :
    0 < 1 + localGrowth b x := by
  have h := mul_le_mul_of_nonneg_left hx (abs_nonneg b)
  have ha : |x*b| < 1 := by rw [abs_mul]; nlinarith
  have hupper := (abs_lt.mp ha).2
  dsimp [localGrowth]
  linarith

theorem unloaded_moment_zero (L s : ℝ) (hs : s ∈ Icc 0 L) (m : ℝ → ℝ)
    (hm : ∀ q ∈ Icc 0 L, HasDerivAt m 0 q) (hfree : m L = 0) : m s = 0 := by
  have hderiv : ∀ q ∈ uIcc s L, HasDerivAt m ((fun _ : ℝ => (0 : ℝ)) q) q := by
    intro q hq
    rw [uIcc_of_le hs.2] at hq
    exact hm q ⟨hs.1.trans hq.1, hq.2⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_const.intervalIntegrable s L)
  simp only [intervalIntegral.integral_zero, hfree, zero_sub] at h
  linarith

theorem unloaded_curvature (K u k : ℝ) (hK : K ≠ 0) (hm : K*(u-k)=0) : u=k := by
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hK)

def Admissible (p : Parameters) (h : History) (T : ℝ) : Prop :=
  0 < p.L ∧ 0 < p.R ∧ 0 < p.U ∧ 0 ≤ p.Q ∧ 0 ≤ p.η ∧ 0 < p.β ∧ 0 < T ∧
  (∀ t ∈ Icc 0 T, 0 < (p.px-h.x p.L t)^2+(p.pz-h.z p.L t)^2) ∧
  (∀ s ∈ Icc 0 p.L, ∀ t ∈ Icc 0 T, |h.b s t| * p.R < 1) ∧
  (∀ t, |h.e t| ≤ 1) ∧ Differentiable ℝ h.e ∧ (∀ s, Continuous (h.q s)) ∧
  (∀ t, Continuous (fun s => h.b s t))

def alignedParameters : Parameters :=
  ⟨1, 1/100, 1, 1, 1, 1, 0, 0, 2, fun _ => 0⟩

def alignedHistory : History :=
  ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
    fun _ _ => 0, fun _ _ => 0, fun s _ => s⟩

theorem aligned_consistency : Components alignedParameters alignedHistory (fun _ => 0) ∧
    Admissible alignedParameters alignedHistory 1 := by
  constructor
  · simp [Components, alignedParameters, alignedHistory, signal, memory, curvature_affine,
      angle, rodX, rodZ, transverseLight]
  · norm_num [Admissible, alignedParameters, alignedHistory]
    exact continuous_const

theorem aligned_external : External alignedParameters alignedHistory (fun _ => 0) := by
  exact (assembled_iff_external alignedParameters (by norm_num [alignedParameters])
    alignedHistory (fun _ => 0)).mp aligned_consistency.1

def instantaneousSignal (L U Q η : ℝ) (e : ℝ → ℝ) (s t : ℝ) : ℝ :=
  η * Real.exp (-Q * delay L U s) * e t

theorem deleted_delay_rejected :
    signal (Real.pi/2) 1 0 1 Real.sin 0 (Real.pi/2) = 0 ∧
    instantaneousSignal (Real.pi/2) 1 0 1 Real.sin 0 (Real.pi/2) = 1 := by
  simp [signal, delay, instantaneousSignal]

theorem deleted_memory_rejected : memory 1 (1/4) (fun _ => 0) 1 = 1/4 ∧
    memory 1 0 (fun _ => 0) 1 = 0 := by norm_num [memory]

theorem reversed_curvature_rejected :
    curvature (1/2) (1/4) ≠ -curvature (1/2) (1/4) := by
  norm_num [curvature_affine]

def ComposedBehavior (p : Parameters) (T : ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ h, Admissible p h T ∧ Components p h y

def SourceBehavior (p : Parameters) (T : ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ h, Admissible p h T ∧ External p h y

theorem behavior_preserved (p : Parameters) (hR : p.R ≠ 0) (T : ℝ) (y : ℝ → ℝ) :
    ComposedBehavior p T y ↔ SourceBehavior p T y := by
  simp only [ComposedBehavior, SourceBehavior, assembled_iff_external p hR]

theorem admitted_behavior_nonempty : SourceBehavior alignedParameters 1 (fun _ => 0) := by
  exact ⟨alignedHistory, aligned_consistency.2, aligned_external⟩

theorem admitted_local_growth_positive (p : Parameters) (h : History) (T s t x : ℝ)
    (ha : Admissible p h T) (hs : s ∈ Icc 0 p.L) (ht : t ∈ Icc 0 T)
    (hx : |x| ≤ p.R) : 0 < 1 + localGrowth (h.b s t) x := by
  rcases ha with ⟨_,_,_,_,_,_,_,_,hg,_⟩
  exact affine_growth_positive p.R (h.b s t) x hx (hg s hs t ht)

theorem delayed_signal_within_unit_domain (t : ℝ) : |Real.sin t| ≤ 1 :=
  Real.abs_sin_le_one t

theorem admitted_transport_balance (p : Parameters) (h : History) (T s t : ℝ)
    (y : ℝ → ℝ) (ha : Admissible p h T) (hc : Components p h y) :
    deriv (h.q s) t - p.U * deriv (fun s => h.q s t) s = -p.Q * h.q s t := by
  rcases ha with ⟨_,_,hU,_,_,_,_,_,_,_,he,_,_⟩
  have hq : h.q = signal p.L p.U p.Q p.η h.e := by
    funext s t
    exact hc.1 s t
  rw [hq]
  exact signal_transport_balance p.L p.U p.Q p.η s t
    (deriv h.e (t-delay p.L p.U s)) (ne_of_gt hU) h.e
    (he (t-delay p.L p.U s)).hasDerivAt

theorem admitted_curvature_evolves (p : Parameters) (h : History) (T s t : ℝ)
    (y : ℝ → ℝ) (ha : Admissible p h T) (hc : Components p h y) :
    HasDerivAt (h.k s) (p.β * h.q s t) t := by
  rcases ha with ⟨_,hR,_,_,_,_,_,_,_,_,_,hq,_⟩
  have hk : h.k s = fun t => curvature p.R (memory p.β (p.b0 s) (h.q s) t) := by
    funext t
    rw [hc.2.2.1 s t, hc.2.1 s t]
  rw [hk]
  exact curvature_transports_dynamics p.R p.β (p.b0 s) t (ne_of_gt hR) (h.q s) (hq s)


theorem unloaded_planar_mechanics (L s K : ℝ) (hs : s ∈ Icc 0 L) (hK : K ≠ 0)
    (nX nZ m theta u k : ℝ → ℝ)
    (hx : ∀ q ∈ Icc 0 L, HasDerivAt nX 0 q)
    (hz : ∀ q ∈ Icc 0 L, HasDerivAt nZ 0 q)
    (hm : ∀ q ∈ Icc 0 L, HasDerivAt m
      (-(Real.cos (theta q)*nX q-Real.sin (theta q)*nZ q)) q)
    (hfreeX : nX L=0) (hfreeZ : nZ L=0) (hfreeM : m L=0)
    (hconstitutive : ∀ q ∈ Icc 0 L, m q=K*(u q-k q)) : u s=k s := by
  have hnx : ∀ q ∈ Icc 0 L, nX q=0 := fun q hq =>
    unloaded_moment_zero L q hq nX hx hfreeX
  have hnz : ∀ q ∈ Icc 0 L, nZ q=0 := fun q hq =>
    unloaded_moment_zero L q hq nZ hz hfreeZ
  have hmzero : ∀ q ∈ Icc 0 L, HasDerivAt m 0 q := by
    intro q hq
    simpa [hnx q hq, hnz q hq] using hm q hq
  have hmvalue := unloaded_moment_zero L s hs m hmzero hfreeM
  exact unloaded_curvature K (u s) (k s) hK ((hconstitutive s hs).symm.trans hmvalue)


theorem orthogonal_curvature_moment_zero (R b : ℝ) :
    (∫ ρ in (0 : ℝ)..R, ∫ φ in (0 : ℝ)..(2*Real.pi),
      (ρ*Real.sin φ) * localGrowth b (ρ*Real.cos φ) * ρ) = 0 := by
  simp_rw [show ∀ ρ φ : ℝ,
      (ρ*Real.sin φ) * localGrowth b (ρ*Real.cos φ) * ρ =
      (-b*ρ^3) * (Real.sin φ*Real.cos φ) by intros; dsimp [localGrowth]; ring]
  simp [intervalIntegral.integral_const_mul, integral_sin_mul_cos₁]

theorem planar_frame_orthogonal (θ : ℝ) :
    Real.cos θ * Real.sin θ + (-Real.sin θ) * Real.cos θ = 0 := by ring

end Moulton


set_option maxHeartbeats 800000

namespace FlexibleRelations
open CategoryTheory

def product (A B : RelCat.{0}) : RelCat.{0} := A × B
def unitObject : RelCat.{0} := Unit
def realObject : RelCat.{0} := ℝ

def tensor {A B C D : RelCat.{0}} (f : A ⟶ B) (g : C ⟶ D) :
    product A C ⟶ product B D :=
  fun x y => f x.1 y.1 ∧ g x.2 y.2

def feedback {A B S : RelCat.{0}} (r : product A S ⟶ product B S) :
    A ⟶ B := fun a b => ∃ s, r (a, s) (b, s)

theorem serial_associative {A B C D : RelCat.{0}}
    (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) :
    (f ≫ g) ≫ h = f ≫ (g ≫ h) := by
  exact Category.assoc f g h
theorem serial_identity {A B : RelCat.{0}} (f : A ⟶ B) :
    (𝟙 A ≫ f = f) ∧ (f ≫ 𝟙 B = f) := by
  exact ⟨Category.id_comp f, Category.comp_id f⟩
theorem tensor_interchange {A B C D E F : RelCat.{0}}
    (f : A ⟶ B) (g : B ⟶ C) (h : D ⟶ E) (k : E ⟶ F) :
    tensor (f ≫ g) (h ≫ k) = tensor f h ≫ tensor g k := by
  apply RelCat.hom_ext
  intro x z
  change ((∃ b, f x.1 b ∧ g b z.1) ∧ (∃ e, h x.2 e ∧ k e z.2)) ↔
    ∃ y : product B E, (f x.1 y.1 ∧ h x.2 y.2) ∧ (g y.1 z.1 ∧ k y.2 z.2)
  constructor
  · rintro ⟨⟨b, hfb, hgb⟩, ⟨e, hhe, hke⟩⟩
    exact ⟨(b, e), ⟨hfb, hhe⟩, ⟨hgb, hke⟩⟩
  · rintro ⟨⟨b, e⟩, ⟨hfb, hhe⟩, ⟨hgb, hke⟩⟩
    exact ⟨⟨b, hfb, hgb⟩, ⟨e, hhe, hke⟩⟩
theorem function_embedding {A B C : Type} (f : A → B) (g : B → C) :
    RelCat.graphFunctor.map (g ∘ f) =
      RelCat.graphFunctor.map f ≫ RelCat.graphFunctor.map g := by
  exact RelCat.graphFunctor.map_comp f g
theorem feedback_preserves_shared_history {A B S : RelCat.{0}}
    (r : product A S ⟶ product B S) (a : A) (b : B) :
    feedback r a b ↔ ∃ s, r (a, s) (b, s) := by
  rfl
def incompatibleLoop : product unitObject realObject ⟶ product unitObject realObject :=
  fun x y => (y.2 : ℝ) = HAdd.hAdd (α := ℝ) (β := ℝ) (γ := ℝ) x.2 (1 : ℝ)

theorem incompatible_feedback_rejected :
    ¬ feedback incompatibleLoop () () := by
  change ¬ ∃ s : ℝ, s = s + 1
  rintro ⟨s, hs⟩
  linarith
theorem forgetting_feedback_accepts_spurious_history :
    ∃ s t : ℝ, incompatibleLoop ((), s) ((), t) := by
  refine ⟨0, 1, ?_⟩
  norm_num [incompatibleLoop]
end FlexibleRelations


#print axioms FlexibleRelations.product
#print axioms FlexibleRelations.unitObject
#print axioms FlexibleRelations.realObject
#print axioms FlexibleRelations.tensor
#print axioms FlexibleRelations.feedback
#print axioms FlexibleRelations.serial_associative
#print axioms FlexibleRelations.serial_identity
#print axioms FlexibleRelations.tensor_interchange
#print axioms FlexibleRelations.function_embedding
#print axioms FlexibleRelations.feedback_preserves_shared_history
#print axioms FlexibleRelations.incompatibleLoop
#print axioms FlexibleRelations.incompatible_feedback_rejected
#print axioms FlexibleRelations.forgetting_feedback_accepts_spurious_history

noncomputable section
open MeasureTheory Set CategoryTheory
open scoped Interval
namespace FiniteMoulton
open Moulton

structure Parameters extends Moulton.Parameters where
  E : ℝ

structure Mechanics where
  u : ℝ → ℝ → ℝ
  nX : ℝ → ℝ → ℝ
  nZ : ℝ → ℝ → ℝ
  m : ℝ → ℝ → ℝ

def stiffness (p : Parameters) : ℝ := p.E * inertia p.R

def initialTheta (p : Parameters) : ℝ → ℝ := angle p.θ0 p.b0

def initialSignal (p : Parameters) : ℝ :=
  transverseLight p.px p.pz (rodX (initialTheta p) p.L)
    (rodZ (initialTheta p) p.L) (initialTheta p p.L)

def prehistory (p : Parameters) (h : History) : Prop :=
  ∀ t ∈ Icc (-p.L/p.U) 0, h.e t=initialSignal p

def transport (p : Parameters) (T : ℝ) (h : History) : Prop :=
  ∀ s ∈ Icc 0 p.L, ∀ t ∈ Icc 0 T, h.q s t=signal p.L p.U p.Q p.η h.e s t

def growth (p : Parameters) (T : ℝ) (h : History) : Prop :=
  ∀ s ∈ Icc 0 p.L, ∀ t ∈ Icc 0 T, h.b s t=memory p.β (p.b0 s) (h.q s) t

def moments (p : Parameters) (T : ℝ) (h : History) : Prop :=
  ∀ s ∈ Icc 0 p.L, ∀ t ∈ Icc 0 T, h.k s t=curvature p.R (h.b s t)

def orientation (p : Parameters) (T : ℝ) (h : History) : Prop :=
  ∀ s ∈ Icc 0 p.L, ∀ t ∈ Icc 0 T, h.θ s t=angle p.θ0 (fun s => h.k s t) s

def positionX (p : Parameters) (T : ℝ) (h : History) : Prop :=
  ∀ s ∈ Icc 0 p.L, ∀ t ∈ Icc 0 T, h.x s t=rodX (fun s => h.θ s t) s

def positionZ (p : Parameters) (T : ℝ) (h : History) : Prop :=
  ∀ s ∈ Icc 0 p.L, ∀ t ∈ Icc 0 T, h.z s t=rodZ (fun s => h.θ s t) s

def feedback (p : Parameters) (T : ℝ) (h : History) : Prop :=
  ∀ t ∈ Icc 0 T, h.e t=transverseLight p.px p.pz (h.x p.L t) (h.z p.L t) (h.θ p.L t)

def readout (p : Parameters) (T : ℝ) (h : History) (y : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, y t=h.θ p.L t

-- Continuity is imposed on carrier extensions. Physical laws use only the stated intervals.
def admissible (p : Parameters) (T : ℝ) (h : History) : Prop :=
  0<p.L ∧ 0<p.R ∧ 0<p.U ∧ 0≤p.Q ∧ 0≤p.η ∧ 0<p.β ∧ 0<p.E ∧ 0<T ∧
  (∀ t ∈ Icc 0 T, 0<(p.px-h.x p.L t)^2+(p.pz-h.z p.L t)^2) ∧
  (∀ s ∈ Icc 0 p.L, ∀ t ∈ Icc 0 T, |h.b s t| * p.R<1) ∧
  Continuous h.e ∧ (∀ s, Continuous (h.q s)) ∧
  (∀ t ∈ Icc 0 T, Continuous (fun s => h.b s t)) ∧
  (∀ t ∈ Icc 0 T, Continuous (fun s => h.k s t)) ∧
  (∀ t ∈ Icc 0 T, Continuous (fun s => h.θ s t)) ∧
  (∀ t ∈ Icc (-p.L/p.U) T, |h.e t|≤1)

def reduced (p : Parameters) (T : ℝ) (h : History) (y : ℝ → ℝ) : Prop :=
  prehistory p h ∧ transport p T h ∧ growth p T h ∧ moments p T h ∧
  orientation p T h ∧ positionX p T h ∧ positionZ p T h ∧ feedback p T h ∧ readout p T h y

def mechanics (p : Parameters) (T : ℝ) (h : History) (v : Mechanics) : Prop :=
  (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 p.L, HasDerivAt (fun s => v.nX s t) 0 s) ∧
  (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 p.L, HasDerivAt (fun s => v.nZ s t) 0 s) ∧
  (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 p.L, HasDerivAt (fun s => v.m s t)
    (-(Real.cos (h.θ s t)*v.nX s t-Real.sin (h.θ s t)*v.nZ s t)) s) ∧
  (∀ t ∈ Icc 0 T, v.nX p.L t=0 ∧ v.nZ p.L t=0 ∧ v.m p.L t=0) ∧
  (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 p.L, v.m s t=stiffness p*(v.u s t-h.k s t))

def full (p : Parameters) (T : ℝ) (h : History) (v : Mechanics) (y : ℝ → ℝ) : Prop :=
  prehistory p h ∧ transport p T h ∧ growth p T h ∧ moments p T h ∧
  (∀ s ∈ Icc 0 p.L, ∀ t ∈ Icc 0 T, h.θ s t=angle p.θ0 (fun s => v.u s t) s) ∧
  positionX p T h ∧ positionZ p T h ∧ feedback p T h ∧ readout p T h y ∧ mechanics p T h v

def lift (h : History) : Mechanics := ⟨h.k,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0⟩

theorem stiffness_positive (p : Parameters) (hE : 0<p.E) (hR : 0<p.R) : 0<stiffness p := by
  unfold stiffness inertia
  positivity

theorem reduced_lifts_full (p : Parameters) (T : ℝ) (h : History) (y : ℝ → ℝ)
    (hr : reduced p T h y) : full p T h (lift h) y := by
  rcases hr with ⟨hp,hq,hb,hk,hθ,hx,hz,he,hy⟩
  refine ⟨hp,hq,hb,hk,hθ,hx,hz,he,hy,?_,?_,?_,?_,?_⟩
  · intros; exact hasDerivAt_const _ 0
  · intros; exact hasDerivAt_const _ 0
  · intro t ht s hs; simpa [lift] using hasDerivAt_const s (0 : ℝ)
  · intros; exact ⟨rfl,rfl,rfl⟩
  · intros; simp [lift]

theorem full_actual_curvature (p : Parameters) (T : ℝ) (h : History) (v : Mechanics)
    (hK : stiffness p ≠ 0) (hm : mechanics p T h v)
    (s t : ℝ) (hs : s ∈ Icc 0 p.L) (ht : t ∈ Icc 0 T) : v.u s t=h.k s t := by
  exact unloaded_planar_mechanics p.L s (stiffness p) hs hK
    (fun s => v.nX s t) (fun s => v.nZ s t) (fun s => v.m s t)
    (fun s => h.θ s t) (fun s => v.u s t) (fun s => h.k s t)
    (hm.1 t ht) (hm.2.1 t ht) (hm.2.2.1 t ht)
    (hm.2.2.2.1 t ht).1 (hm.2.2.2.1 t ht).2.1 (hm.2.2.2.1 t ht).2.2
    (hm.2.2.2.2 t ht)

theorem angle_congr_interval (L θ0 s : ℝ) (hs : s ∈ Icc 0 L) (f g : ℝ → ℝ)
    (heq : ∀ r ∈ Icc 0 L, f r=g r) : angle θ0 f s=angle θ0 g s := by
  unfold angle
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hs.1] at hr
  exact heq r ⟨hr.1,hr.2.trans hs.2⟩

theorem full_reduces (p : Parameters) (T : ℝ) (h : History) (v : Mechanics)
    (y : ℝ → ℝ) (hK : stiffness p≠0) (hf : full p T h v y) : reduced p T h y := by
  rcases hf with ⟨hp,hq,hb,hk,hθ,hx,hz,he,hy,hm⟩
  refine ⟨hp,hq,hb,hk,?_,hx,hz,he,hy⟩
  intro s hs t ht
  rw [hθ s hs t ht]
  exact angle_congr_interval p.L p.θ0 s hs _ _
    (fun r hr => full_actual_curvature p T h v hK hm r t hr ht)

theorem components_iff_full_source (p : Parameters) (T : ℝ) (h : History)
    (y : ℝ → ℝ) (hK : stiffness p≠0) : reduced p T h y ↔ ∃ v, full p T h v y := by
  exact ⟨fun hr => ⟨lift h,reduced_lifts_full p T h y hr⟩,
    fun ⟨v,hf⟩ => full_reduces p T h v y hK hf⟩

theorem delay_domain (L U s : ℝ) (hU : 0<U) (hs : s ∈ Icc 0 L) :
    0≤delay L U s ∧ delay L U s≤L/U := by
  dsimp [delay]
  constructor
  · exact div_nonneg (sub_nonneg.mpr hs.2) hU.le
  · apply (div_le_div_right hU).mpr
    linarith [hs.1]

theorem delayed_argument_in_history (L U T s t : ℝ) (hU : 0<U)
    (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 T) :
    t-delay L U s ∈ Icc (-L/U) T := by
  rcases delay_domain L U s hU hs with ⟨h0,hmax⟩
  rw [neg_div]
  constructor <;> linarith [ht.1,ht.2]

theorem initial_transport (p : Parameters) (T : ℝ) (h : History)
    (hU : 0<p.U) (hT : 0≤T) (hp : prehistory p h) (hq : transport p T h)
    (s : ℝ) (hs : s ∈ Icc 0 p.L) :
    h.q s 0=p.η*Real.exp (-p.Q*delay p.L p.U s)*initialSignal p := by
  rw [hq s hs 0 ⟨le_rfl,hT⟩]
  unfold signal
  rw [hp (0-delay p.L p.U s) (delayed_argument_in_history p.L p.U 0 s 0 hU hs ⟨le_rfl,le_rfl⟩)]

theorem initial_growth (p : Parameters) (T : ℝ) (h : History) (hT : 0≤T)
    (hg : growth p T h) (s : ℝ) (hs : s ∈ Icc 0 p.L) : h.b s 0=p.b0 s := by
  rw [hg s hs 0 ⟨le_rfl,hT⟩,memory_initial]

theorem signal_characteristic (L U Q η s t δ : ℝ) (hU : U≠0) (e : ℝ → ℝ) :
    signal L U Q η e (s-U*δ) (t+δ)=Real.exp (-Q*δ)*signal L U Q η e s t := by
  have hd : delay L U (s-U*δ)=delay L U s+δ := by
    dsimp [delay]; field_simp; ring
  rw [signal,hd]
  have ht : t+δ-(delay L U s+δ)=t-delay L U s := by ring
  rw [ht]
  have he : -Q*(delay L U s+δ)=-Q*δ + -Q*delay L U s := by ring
  rw [he,Real.exp_add]
  dsimp [signal]
  ring

theorem transport_characteristic (p : Parameters) (T : ℝ) (h : History)
    (hU : p.U≠0) (hq : transport p T h) (s t δ : ℝ)
    (hs : s ∈ Icc 0 p.L) (ht : t ∈ Icc 0 T)
    (hs' : s-p.U*δ ∈ Icc 0 p.L) (ht' : t+δ ∈ Icc 0 T) :
    h.q (s-p.U*δ) (t+δ)=Real.exp (-p.Q*δ)*h.q s t := by
  rw [hq _ hs' _ ht',hq _ hs _ ht]
  exact signal_characteristic _ _ _ _ _ _ _ hU _

theorem angular_rate_within (p : Parameters) (T : ℝ) (h : History)
    (ho : orientation p T h) (hk : ∀ t ∈ Icc 0 T, Continuous (fun s => h.k s t))
    (s t : ℝ) (hs : s ∈ Icc 0 p.L) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => h.θ s t) (h.k s t) (Icc 0 p.L) s := by
  exact (angle_spatial p.θ0 s (fun s => h.k s t) (hk t ht)).hasDerivWithinAt.congr_of_mem
    (fun r hr => ho r hr t ht) hs

theorem rod_tangent_within (p : Parameters) (T : ℝ) (h : History)
    (hx : positionX p T h) (hz : positionZ p T h)
    (hθ : ∀ t ∈ Icc 0 T, Continuous (fun s => h.θ s t))
    (s t : ℝ) (hs : s ∈ Icc 0 p.L) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => h.x s t) (Real.sin (h.θ s t)) (Icc 0 p.L) s ∧
    HasDerivWithinAt (fun s => h.z s t) (Real.cos (h.θ s t)) (Icc 0 p.L) s := by
  rcases rod_spatial (fun s => h.θ s t) (hθ t ht) s with ⟨hdx,hdz⟩
  exact ⟨hdx.hasDerivWithinAt.congr_of_mem (fun r hr => hx r hr t ht) hs,
    hdz.hasDerivWithinAt.congr_of_mem (fun r hr => hz r hr t ht) hs⟩

theorem clamped_base (p : Parameters) (T : ℝ) (h : History) (y : ℝ → ℝ)
    (hL : 0≤p.L) (hr : reduced p T h y) (t : ℝ) (ht : t ∈ Icc 0 T) :
    h.θ 0 t=p.θ0 ∧ h.x 0 t=0 ∧ h.z 0 t=0 := by
  rcases hr with ⟨_,_,_,_,ho,hx,hz,_⟩
  rw [ho 0 ⟨le_rfl,hL⟩ t ht,hx 0 ⟨le_rfl,hL⟩ t ht,hz 0 ⟨le_rfl,hL⟩ t ht]
  simp [angle,rodX,rodZ]

theorem director_equations (p : Parameters) (T : ℝ) (h : History)
    (ho : orientation p T h) (hk : ∀ t ∈ Icc 0 T, Continuous (fun s => h.k s t))
    (s t : ℝ) (hs : s ∈ Icc 0 p.L) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => Real.sin (h.θ s t)) (Real.cos (h.θ s t)*h.k s t) (Icc 0 p.L) s ∧
    HasDerivWithinAt (fun s => Real.cos (h.θ s t)) (-Real.sin (h.θ s t)*h.k s t) (Icc 0 p.L) s := by
  have ha:=angular_rate_within p T h ho hk s t hs ht
  exact ⟨ha.sin,ha.cos⟩

theorem growth_rate_within (p : Parameters) (T : ℝ) (h : History)
    (hg : growth p T h) (hq : ∀ s, Continuous (h.q s))
    (s t : ℝ) (hs : s ∈ Icc 0 p.L) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (h.b s) (p.β*h.q s t) (Icc 0 T) t := by
  exact (memory_evolves p.β (p.b0 s) t (h.q s) (hq s)).hasDerivWithinAt.congr_of_mem
    (fun r hr => hg s hs r hr) ht

theorem auxin_growth_rate_within (p : Parameters) (T : ℝ) (h : History)
    (hg : growth p T h) (hq : ∀ s, Continuous (h.q s))
    (s t x : ℝ) (hs : s ∈ Icc 0 p.L) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun t => localGrowth (h.b s t) x)
      (p.β*(-x*h.q s t)) (Icc 0 T) t := by
  convert (growth_rate_within p T h hg hq s t hs ht).const_mul (-x) using 1 <;>
    dsimp [localGrowth] <;> ring

theorem curvature_rate_within (p : Parameters) (T : ℝ) (h : History)
    (hR : p.R≠0) (hg : growth p T h) (hm : moments p T h) (hq : ∀ s, Continuous (h.q s))
    (s t : ℝ) (hs : s ∈ Icc 0 p.L) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (h.k s) (p.β*h.q s t) (Icc 0 T) t := by
  apply (growth_rate_within p T h hg hq s t hs ht).congr_of_mem _ ht
  intro r hr
  rw [hm s hs r hr,curvature_affine _ _ hR]

theorem initial_orientation (p : Parameters) (T : ℝ) (h : History) (y : ℝ → ℝ)
    (hR : p.R≠0) (hT : 0≤T) (hr : reduced p T h y) (s : ℝ) (hs : s ∈ Icc 0 p.L) :
    h.θ s 0=initialTheta p s := by
  rcases hr with ⟨_,_,hg,hm,ho,_⟩
  rw [ho s hs 0 ⟨le_rfl,hT⟩]
  apply angle_congr_interval p.L p.θ0 s hs
  intro r hr
  rw [hm r hr 0 ⟨le_rfl,hT⟩,curvature_affine _ _ hR,initial_growth p T h hT hg r hr]

def aligned : Parameters := ⟨alignedParameters,1⟩

theorem aligned_admissible : admissible aligned 1 alignedHistory := by
  norm_num [admissible,aligned,alignedParameters,alignedHistory]
  exact ⟨(continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))),
    fun t ht0 ht1 => (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))⟩

theorem aligned_reduced : reduced aligned 1 alignedHistory (fun _ => 0) := by
  simp [reduced,prehistory,initialSignal,initialTheta,transport,growth,moments,orientation,
    positionX,positionZ,feedback,readout,aligned,alignedParameters,alignedHistory,signal,
    memory,curvature_affine,angle,rodX,rodZ,transverseLight]

def sourceBehavior (p : Parameters) (T : ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ h v, admissible p T h ∧ full p T h v y

theorem admitted_full_source_nonempty : sourceBehavior aligned 1 (fun _ => 0) := by
  exact ⟨alignedHistory,lift alignedHistory,aligned_admissible,
    reduced_lifts_full aligned 1 alignedHistory _ aligned_reduced⟩

abbrev State : RelCat := History
abbrev Output : RelCat := ℝ → ℝ
abbrev UnitObject : RelCat := Unit

def guard (P : History → Prop) : State ⟶ State := fun a b => b=a ∧ P a

theorem guard_comp (P Q : History → Prop) :
    guard P ≫ guard Q = guard (fun h => P h ∧ Q h) := by
  funext a b
  apply propext
  change (∃ c, (c=a ∧ P a) ∧ (b=c ∧ Q c)) ↔ b=a ∧ P a ∧ Q a
  constructor
  · rintro ⟨c,⟨rfl,hp⟩,hb,hq⟩
    exact ⟨hb,hp,hq⟩
  · rintro ⟨hb,hp,hq⟩
    exact ⟨a,⟨rfl,hp⟩,hb,hq⟩

def arrows (p : Parameters) (T : ℝ) : State ⟶ State :=
  guard (prehistory p) ≫ guard (transport p T) ≫ guard (growth p T) ≫
  guard (moments p T) ≫ guard (orientation p T) ≫ guard (positionX p T) ≫ guard (positionZ p T)

def openLoop (p : Parameters) (T : ℝ) :
    FlexibleRelations.product UnitObject State ⟶ FlexibleRelations.product Output State :=
  fun a b => ∃ checked, arrows p T a.2 checked ∧ admissible p T checked ∧
    readout p T checked b.1 ∧
    (∀ t ∈ Icc 0 T, b.2.e t=transverseLight p.px p.pz
      (checked.x p.L t) (checked.z p.L t) (checked.θ p.L t))

def composition (p : Parameters) (T : ℝ) : UnitObject ⟶ Output :=
  FlexibleRelations.feedback (openLoop p T)

theorem categorical_reduced (p : Parameters) (T : ℝ) (y : ℝ → ℝ) :
    composition p T () y ↔ ∃ h, admissible p T h ∧ reduced p T h y := by
  simp only [composition,FlexibleRelations.feedback,openLoop,arrows,guard_comp,guard]
  constructor
  · rintro ⟨h,c,⟨hc,hp,hq,hg,hm,ho,hx,hz⟩,ha,hy,he⟩
    subst c
    exact ⟨h,ha,hp,hq,hg,hm,ho,hx,hz,he,hy⟩
  · rintro ⟨h,ha,hp,hq,hg,hm,ho,hx,hz,he,hy⟩
    exact ⟨h,h,⟨rfl,hp,hq,hg,hm,ho,hx,hz⟩,ha,hy,he⟩

theorem categorical_composition_equals_full_source (p : Parameters) (T : ℝ) (y : ℝ → ℝ)
    (hK : stiffness p≠0) : composition p T () y ↔ sourceBehavior p T y := by
  rw [categorical_reduced]
  constructor
  · rintro ⟨h,ha,hr⟩
    exact ⟨h,lift h,ha,reduced_lifts_full p T h y hr⟩
  · rintro ⟨h,v,ha,hf⟩
    exact ⟨h,ha,full_reduces p T h v y hK hf⟩

theorem categorical_nonempty : composition aligned 1 () (fun _ => 0) := by
  exact (categorical_reduced aligned 1 _).mpr ⟨alignedHistory,aligned_admissible,aligned_reduced⟩

theorem full_director_and_rod (p : Parameters) (T : ℝ) (h : History) (v : Mechanics)
    (y : ℝ → ℝ) (ha : admissible p T h) (hf : full p T h v y)
    (s t : ℝ) (hs : s ∈ Icc 0 p.L) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => h.θ s t) (v.u s t) (Icc 0 p.L) s ∧
    HasDerivWithinAt (fun s => Real.sin (h.θ s t)) (Real.cos (h.θ s t)*v.u s t) (Icc 0 p.L) s ∧
    HasDerivWithinAt (fun s => Real.cos (h.θ s t)) (-Real.sin (h.θ s t)*v.u s t) (Icc 0 p.L) s ∧
    HasDerivWithinAt (fun s => h.x s t) (Real.sin (h.θ s t)) (Icc 0 p.L) s ∧
    HasDerivWithinAt (fun s => h.z s t) (Real.cos (h.θ s t)) (Icc 0 p.L) s := by
  rcases ha with ⟨hL,hR,hU,hQ,hη,hβ,hE,hT,hsep,hpos,he,hq,hb,hk,hθ,hbound⟩
  have hK:=ne_of_gt (stiffness_positive p hE hR)
  have hr:=full_reduces p T h v y hK hf
  have hm : mechanics p T h v := hf.2.2.2.2.2.2.2.2.2
  rw [full_actual_curvature p T h v hK hm s t hs ht]
  rcases hr with ⟨_,_,_,_,ho,hx,hz,_⟩
  rcases director_equations p T h ho hk s t hs ht with ⟨hdx,hdz⟩
  rcases rod_tangent_within p T h hx hz hθ s t hs ht with ⟨hrx,hrz⟩
  exact ⟨angular_rate_within p T h ho hk s t hs ht,hdx,hdz,hrx,hrz⟩

theorem full_clamp_and_free_tip (p : Parameters) (T : ℝ) (h : History) (v : Mechanics)
    (y : ℝ → ℝ) (hL : 0≤p.L) (hK : stiffness p≠0) (hf : full p T h v y)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    (h.θ 0 t=p.θ0 ∧ h.x 0 t=0 ∧ h.z 0 t=0) ∧
    (v.nX p.L t=0 ∧ v.nZ p.L t=0 ∧ v.m p.L t=0) := by
  have hm : mechanics p T h v := hf.2.2.2.2.2.2.2.2.2
  exact ⟨clamped_base p T h y hL (full_reduces p T h v y hK hf) t ht,hm.2.2.2.1 t ht⟩

def nonzeroTipForce (h : History) : Mechanics :=
  ⟨h.k,fun _ _ => 1,fun _ _ => 0,fun _ _ => 0⟩

theorem nonzero_tip_force_rejected (p : Parameters) (T : ℝ) (h : History) (hT : 0≤T) :
    ¬ mechanics p T h (nonzeroTipForce h) := by
  intro hm
  have hf:=(hm.2.2.2.1 0 ⟨le_rfl,hT⟩).1
  norm_num [nonzeroTipForce] at hf

def cornerHistory (t : ℝ) : ℝ := (1/2)+max t 0

theorem prescribed_history_can_have_corner : Continuous cornerHistory ∧
    (∀ t ∈ Icc (-1 : ℝ) 0, cornerHistory t=1/2) ∧ cornerHistory (1/4)=3/4 := by
  refine ⟨continuous_const.add (continuous_id.max continuous_const),?_,?_⟩
  · intro t ht
    simp [cornerHistory,max_eq_right ht.2]
  · norm_num [cornerHistory]

theorem initial_attenuation_nonzero :
    signal 1 1 1 1 cornerHistory 0 0=Real.exp (-1)/2 ∧ 0<Real.exp (-1)/2 := by
  constructor
  · norm_num [signal,delay,cornerHistory]
    ring
  · positivity

theorem classical_transport_where_regular (p : Parameters) (h : History) (s t de : ℝ)
    (hU : p.U≠0) (he : HasDerivAt h.e de (t-delay p.L p.U s)) :
    deriv (signal p.L p.U p.Q p.η h.e s) t -
      p.U*deriv (fun r => signal p.L p.U p.Q p.η h.e r t) s =
        -p.Q*signal p.L p.U p.Q p.η h.e s t :=
  signal_transport_balance _ _ _ _ _ _ _ hU _ he

theorem local_stretch_and_curvature (p : Parameters) (T : ℝ) (h : History)
    (hR : p.R≠0) (hm : moments p T h) (s t : ℝ)
    (hs : s ∈ Icc 0 p.L) (ht : t ∈ Icc 0 T) :
    stretch p.R (h.b s t)=1 ∧ h.k s t=h.b s t := by
  exact ⟨stretch_affine _ _, (hm s hs t ht).trans (curvature_affine _ _ hR)⟩

theorem actual_frame_orthonormal (θ : ℝ) :
    (Real.sin θ)^2+(Real.cos θ)^2=1 ∧
    (Real.cos θ)^2+(-Real.sin θ)^2=1 ∧
    Real.cos θ*Real.sin θ+(-Real.sin θ)*Real.cos θ=0 := by
  refine ⟨rod_unit_tangent θ,?_,planar_frame_orthogonal θ⟩
  nlinarith [Real.sin_sq_add_cos_sq θ]

end FiniteMoulton

namespace MoultonDimensions
abbrev Dim := ℤ × ℤ × ℤ

def length : Dim := (1,0,0)
def time : Dim := (0,1,0)
def auxin : Dim := (0,0,1)
def scalar : Dim := (0,0,0)
def speed : Dim := length-time
def turnover : Dim := -time
def signalCoefficient : Dim := auxin-length
def growthSensitivity : Dim := -auxin-time
def growthCoefficient : Dim := -length
def diskArea : Dim := length+length
def diskInertia : Dim := length+length+length+length

theorem delay : length-speed=time := by decide
theorem exponential_argument : turnover+(length-speed)=scalar := by decide
theorem optical_signal : signalCoefficient+scalar+scalar=auxin-length := by decide
theorem differential_auxin : length+signalCoefficient=auxin := by decide
theorem transport_balance :
    signalCoefficient-time=speed+(signalCoefficient-length) ∧
    signalCoefficient-time=turnover+signalCoefficient := by decide
theorem growth_memory : growthSensitivity+(signalCoefficient+time)=growthCoefficient := by decide
theorem initial_and_accumulated_growth : growthCoefficient=growthSensitivity+signalCoefficient+time := by decide
theorem local_growth_strain : length+growthCoefficient=scalar := by decide
theorem growth_evolution : scalar-time=growthSensitivity+auxin := by decide
theorem mean_growth : (scalar+diskArea)-diskArea=scalar := by decide
theorem curvature_moment : (length+scalar+diskArea)-diskInertia=growthCoefficient := by decide
theorem curvature_evolution : growthCoefficient-time=growthSensitivity+signalCoefficient := by decide
theorem rod_inclination : growthCoefficient+length=scalar := by decide
theorem rod_position : scalar+length=length := by decide
theorem source_direction_feedback : (length+scalar)-length=scalar := by decide
theorem tip_angle_output : scalar=scalar := rfl
end MoultonDimensions


namespace MoultonMechanicsDimensions

abbrev Dim := ℤ × ℤ × ℤ × ℤ
def scalar : Dim := (0, 0, 0, 0)
def length : Dim := (1, 0, 0, 0)
def time : Dim := (0, 1, 0, 0)
def auxin : Dim := (0, 0, 1, 0)
def force : Dim := (0, 0, 0, 1)
def moment : Dim := force + length
def young : Dim := force - (length + length)
def inertia : Dim := length + length + length + length
def stiffness : Dim := force + length + length
def curvature : Dim := -length
def forceDensity : Dim := force - length

theorem bending_stiffness : young + inertia = stiffness := by decide
theorem bending_moment : stiffness + curvature = moment := by decide
theorem force_balance : force - length = forceDensity := by decide
theorem moment_balance : moment - length = scalar + force := by decide
theorem tangent_is_dimensionless : length - length = scalar := by decide
theorem tangent_derivative : scalar - length = curvature + scalar := by decide
theorem intrinsic_curvature_difference : curvature = curvature := rfl
theorem constitutive_curvature_difference : moment - stiffness = curvature := by decide
theorem rod_position : scalar + length = length := by decide
theorem rod_angle : curvature + length = scalar := by decide
theorem free_tip_force : force = force := rfl
theorem free_tip_moment : moment = moment := rfl

end MoultonMechanicsDimensions

namespace MoultonRegistry
open CategoryTheory
open FiniteMoulton

def stages (p : Parameters) (T : ℝ) : State ⟶ State :=
  guard (admissible p T) ≫ guard (prehistory p) ≫ guard (transport p T) ≫
  guard (growth p T) ≫ guard (moments p T) ≫ guard (orientation p T) ≫
  guard (positionX p T) ≫ guard (positionZ p T) ≫ guard (feedback p T)

def output (p : Parameters) (T : ℝ) : State ⟶ Output := readout p T

def diagram (p : Parameters) (T : ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ h, (stages p T ≫ output p T) h y

theorem diagram_equals_reviewed_composition (p : Parameters) (T : ℝ) (y : ℝ → ℝ) :
    diagram p T y ↔ composition p T () y := by
  rw [categorical_reduced]
  change (∃ h, ∃ c, stages p T h c ∧ output p T c y) ↔ _
  simp only [stages,FiniteMoulton.guard_comp,FiniteMoulton.guard,MoultonRegistry.output,FiniteMoulton.reduced]
  constructor
  · rintro ⟨h,c,⟨hc,ha,hp,ht,hg,hm,ho,hx,hz,hf⟩,hy⟩
    subst c
    exact ⟨h,ha,hp,ht,hg,hm,ho,hx,hz,hf,hy⟩
  · rintro ⟨h,ha,hp,ht,hg,hm,ho,hx,hz,hf,hy⟩
    exact ⟨h,h,⟨rfl,ha,hp,ht,hg,hm,ho,hx,hz,hf⟩,hy⟩

theorem diagram_equals_full_source (p : Parameters) (T : ℝ) (y : ℝ → ℝ)
    (hK : stiffness p ≠ 0) : diagram p T y ↔ sourceBehavior p T y := by
  rw [diagram_equals_reviewed_composition,categorical_composition_equals_full_source p T y hK]

end MoultonRegistry


noncomputable section
open CategoryTheory Set
namespace MoultonPorts
open Moulton FiniteMoulton

abbrev Signal : RelCat := ℝ → ℝ
abbrev Field : RelCat := ℝ → ℝ → ℝ
abbrev Triple : RelCat := Field × (Field × Signal)
abbrev Copies : RelCat := Field × (Field × Field)

def transportPort (p : FiniteMoulton.Parameters) (T : ℝ) : Signal ⟶ Field :=
  fun e q => ∀ s ∈ Icc 0 p.L, ∀ t ∈ Icc 0 T,
    q s t = signal p.L p.U p.Q p.η e s t

def growthPort (p : FiniteMoulton.Parameters) (T : ℝ) : Field ⟶ Field :=
  fun q b => ∀ s ∈ Icc 0 p.L, ∀ t ∈ Icc 0 T,
    b s t = memory p.β (p.b0 s) (q s) t

def momentPort (p : FiniteMoulton.Parameters) (T : ℝ) : Field ⟶ Field :=
  fun b k => ∀ s ∈ Icc 0 p.L, ∀ t ∈ Icc 0 T, k s t = curvature p.R (b s t)

def anglePort (p : FiniteMoulton.Parameters) (T : ℝ) : Field ⟶ Field :=
  fun k θ => ∀ s ∈ Icc 0 p.L, ∀ t ∈ Icc 0 T,
    θ s t = angle p.θ0 (fun s => k s t) s

def horizontalPort (p : FiniteMoulton.Parameters) (T : ℝ) : Field ⟶ Field :=
  fun θ x => ∀ s ∈ Icc 0 p.L, ∀ t ∈ Icc 0 T,
    x s t = rodX (fun s => θ s t) s

def verticalPort (p : FiniteMoulton.Parameters) (T : ℝ) : Field ⟶ Field :=
  fun θ z => ∀ s ∈ Icc 0 p.L, ∀ t ∈ Icc 0 T,
    z s t = rodZ (fun s => θ s t) s

def tipPort (p : FiniteMoulton.Parameters) (T : ℝ) : Field ⟶ Signal :=
  fun θ y => ∀ t ∈ Icc 0 T, y t = θ p.L t

def lightPort (p : FiniteMoulton.Parameters) (T : ℝ) : Triple ⟶ Signal :=
  fun xyz e => ∀ t ∈ Icc 0 T,
    e t = transverseLight p.px p.pz (xyz.1 p.L t) (xyz.2.1 p.L t) (xyz.2.2 t)

def copyAngle : Field ⟶ Copies := fun θ c => c = (θ, (θ, θ))

def branches (p : FiniteMoulton.Parameters) (T : ℝ) : Field ⟶ Triple :=
  copyAngle ≫ FlexibleRelations.tensor (horizontalPort p T)
    (FlexibleRelations.tensor (verticalPort p T) (tipPort p T))

theorem branches_are_shared_angle (p : FiniteMoulton.Parameters) (T : ℝ)
    (θ x z : Field) (y : Signal) :
    branches p T θ (x, (z, y)) ↔
      horizontalPort p T θ x ∧ verticalPort p T θ z ∧ tipPort p T θ y := by
  change (∃ c, c = (θ, (θ, θ)) ∧
    horizontalPort p T c.1 x ∧ verticalPort p T c.2.1 z ∧ tipPort p T c.2.2 y) ↔ _
  simp only [exists_eq_left]

def spine (p : FiniteMoulton.Parameters) (T : ℝ) : Signal ⟶ Field :=
  transportPort p T ≫ growthPort p T ≫ momentPort p T ≫ anglePort p T

theorem spine_keeps_local_laws (p : FiniteMoulton.Parameters) (T : ℝ)
    (e : Signal) (θ : Field) : spine p T e θ ↔
    ∃ q b k, transportPort p T e q ∧ growthPort p T q b ∧
      momentPort p T b k ∧ anglePort p T k θ := by
  simp only [spine, RelCat.Hom.rel_comp_apply₂]
  constructor
  · rintro ⟨q,hq,b,hb,k,hk,hθ⟩
    exact ⟨q,b,k,hq,hb,hk,hθ⟩
  · rintro ⟨q,b,k,hq,hb,hk,hθ⟩
    exact ⟨q,hq,b,hb,k,hk,hθ⟩

-- Ports share the same fields, including the uneliminated domain constraints.
def network (p : FiniteMoulton.Parameters) (T : ℝ) (h : History) (y : Signal) : Prop :=
  admissible p T h ∧ prehistory p h ∧
  transportPort p T h.e h.q ∧ growthPort p T h.q h.b ∧
  momentPort p T h.b h.k ∧ anglePort p T h.k h.θ ∧
  branches p T h.θ (h.x, (h.z, y)) ∧ lightPort p T (h.x, (h.z, y)) h.e

theorem network_equals_source_components (p : FiniteMoulton.Parameters) (T : ℝ)
    (h : History) (y : Signal) :
    network p T h y ↔ admissible p T h ∧ reduced p T h y := by
  unfold network
  rw [branches_are_shared_angle]
  constructor
  · rintro ⟨ha,hp,hq,hb,hk,hθ,⟨hx,hz,hy⟩,he⟩
    refine ⟨ha,hp,hq,hb,hk,hθ,hx,hz,?_,hy⟩
    intro t ht
    simpa only [hy t ht] using he t ht
  · rintro ⟨ha,hp,hq,hb,hk,hθ,hx,hz,he,hy⟩
    refine ⟨ha,hp,hq,hb,hk,hθ,⟨hx,hz,hy⟩,?_⟩
    intro t ht
    simpa only [hy t ht] using he t ht

def openPorts (p : FiniteMoulton.Parameters) (T : ℝ) :
    FlexibleRelations.product UnitObject State ⟶ FlexibleRelations.product Signal State :=
  fun a b => admissible p T a.2 ∧ prehistory p a.2 ∧
    transportPort p T a.2.e a.2.q ∧ growthPort p T a.2.q a.2.b ∧
    momentPort p T a.2.b a.2.k ∧ anglePort p T a.2.k a.2.θ ∧
    branches p T a.2.θ (a.2.x, (a.2.z, b.1)) ∧
    lightPort p T (a.2.x, (a.2.z, b.1)) b.2.e

def composition (p : FiniteMoulton.Parameters) (T : ℝ) : UnitObject ⟶ Signal :=
  FlexibleRelations.feedback (openPorts p T)

theorem physical_ports_equal_reviewed_composition (p : FiniteMoulton.Parameters)
    (T : ℝ) (y : Signal) :
    composition p T () y ↔ FiniteMoulton.composition p T () y := by
  rw [FiniteMoulton.categorical_reduced]
  change (∃ h, network p T h y) ↔ _
  simp only [network_equals_source_components]

theorem physical_ports_equal_full_source (p : FiniteMoulton.Parameters)
    (T : ℝ) (y : Signal) (hK : stiffness p ≠ 0) :
    composition p T () y ↔ sourceBehavior p T y := by
  rw [physical_ports_equal_reviewed_composition,
      categorical_composition_equals_full_source p T y hK]

end MoultonPorts
