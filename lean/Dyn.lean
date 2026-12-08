import Prelude
import Mathlib.CategoryTheory.Category.Basic

namespace FormalGen

/-- The environment is prescribed externally and has no evolution law here. -/
structure DynObjC where
  n : ℕ
  m : ℕ
  f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)
  dom : (Fin n → ℝ) → Prop := fun _ => True

abbrev DynObjC.State (S : DynObjC) := Fin S.n → ℝ
abbrev DynObjC.Env (S : DynObjC) := Fin S.m → ℝ

/-- State maps carry ambient derivatives and preserve the vector field on the domain. -/
structure DynMorC (S T : DynObjC) where
  alpha : S.State → T.State
  alpha_env : S.Env → T.Env
  jac : {x // S.dom x} → S.State →L[ℝ] T.State
  maps : ∀ x, S.dom x → T.dom (alpha x)
  deriv : ∀ x (hx : S.dom x), HasFDerivAt alpha (jac ⟨x, hx⟩) x
  commutes : ∀ x (hx : S.dom x) e,
    jac ⟨x, hx⟩ (S.f x e) = T.f (alpha x) (alpha_env e)

/-- The chain rule transports any supplied trajectory. No existence assertion is needed. -/
theorem DynMorC.sim {S T : DynObjC} (a : DynMorC S T)
    (x : ℝ → S.State) (e : ℝ → S.Env) (t : ℝ)
    (hd : ∀ r, S.dom (x r)) (h : HasDerivAt x (S.f (x t) (e t)) t) :
    HasDerivAt (fun r => a.alpha (x r))
      (T.f (a.alpha (x t)) (a.alpha_env (e t))) t := by
  simpa only [a.commutes] using (a.deriv (x t) (hd t)).comp_hasDerivAt t h

/-- Ambient derivative uniqueness determines the Jacobian even on a singleton domain. -/
@[ext] theorem DynMorC.ext {S T : DynObjC} {a b : DynMorC S T}
    (ha : a.alpha = b.alpha) (he : a.alpha_env = b.alpha_env) : a = b := by
  cases a with
  | mk a ae aj am ad ac =>
    cases b with
    | mk b be bj bm bd bc =>
      dsimp at ha he
      subst b
      subst be
      have hj : aj = bj := funext fun x => (ad x x.property).unique (bd x x.property)
      subst bj
      rfl

def DynMorC.id (S : DynObjC) : DynMorC S S where
  alpha := fun x => x
  alpha_env := fun e => e
  jac := fun _ => ContinuousLinearMap.id ℝ S.State
  maps := fun _ h => h
  deriv := fun x _ => hasFDerivAt_id x
  commutes := fun _ _ _ => rfl

/-- Retain derivatives only where the declared state domain holds. -/
def DynMorC.ofDerivOn {S T : DynObjC} (alpha : S.State → T.State)
    (alpha_env : S.Env → T.Env) (jac : S.State → S.State →L[ℝ] T.State)
    (deriv : ∀ x, S.dom x → HasFDerivAt alpha (jac x) x)
    (maps : ∀ x, S.dom x → T.dom (alpha x))
    (commutes : ∀ x, S.dom x → ∀ e, jac x (S.f x e) = T.f (alpha x) (alpha_env e)) :
    DynMorC S T where
  alpha := alpha
  alpha_env := alpha_env
  jac := fun x => jac x
  maps := maps
  deriv := deriv
  commutes := commutes

/-- Restrict a globally differentiable state map to the declared domain. -/
def DynMorC.ofDeriv {S T : DynObjC} (alpha : S.State → T.State)
    (alpha_env : S.Env → T.Env) (jac : S.State → S.State →L[ℝ] T.State)
    (deriv : ∀ x, HasFDerivAt alpha (jac x) x)
    (commutes : ∀ x, S.dom x → ∀ e, jac x (S.f x e) = T.f (alpha x) (alpha_env e))
    (maps : ∀ x, S.dom x → T.dom (alpha x) := by intros; trivial) : DynMorC S T :=
  ofDerivOn alpha alpha_env jac (fun x _ => deriv x) maps commutes

/-- An affine state map has its constant linear part as derivative. -/
def DynMorC.ofAffine {S T : DynObjC} (L : S.State →L[ℝ] T.State)
    (b : T.State) (alpha_env : S.Env → T.Env)
    (commutes : ∀ x, S.dom x → ∀ e, L (S.f x e) = T.f (L x + b) (alpha_env e))
    (maps : ∀ x, S.dom x → T.dom (L x + b) := by intros; trivial) : DynMorC S T :=
  ofDeriv (fun x => L x + b) alpha_env (fun _ => L)
    (fun _ => L.hasFDerivAt.add_const b) commutes maps

def DynMorC.comp {S T U : DynObjC}
    (a : DynMorC S T) (b : DynMorC T U) : DynMorC S U where
  alpha := fun x => b.alpha (a.alpha x)
  alpha_env := fun e => b.alpha_env (a.alpha_env e)
  jac := fun x => (b.jac ⟨a.alpha x, a.maps x x.property⟩).comp (a.jac x)
  maps := fun x hx => b.maps (a.alpha x) (a.maps x hx)
  deriv := fun x hx => (b.deriv (a.alpha x) (a.maps x hx)).comp x (a.deriv x hx)
  commutes := by
    intro x hx e
    simp only [ContinuousLinearMap.comp_apply, a.commutes, b.commutes]

instance dynamicCategory : CategoryTheory.Category DynObjC where
  Hom := DynMorC
  id := DynMorC.id
  comp := DynMorC.comp
  id_comp f := by apply DynMorC.ext <;> rfl
  comp_id f := by apply DynMorC.ext <;> rfl
  assoc f g h := by apply DynMorC.ext <;> rfl

theorem dynamic_identity {S T : DynObjC} (f : DynMorC S T) :
    (DynMorC.id S).comp f = f ∧ f.comp (DynMorC.id T) = f :=
  ⟨dynamicCategory.id_comp f, dynamicCategory.comp_id f⟩

theorem dynamic_associative {R S T U : DynObjC}
    (f : DynMorC R S) (g : DynMorC S T) (h : DynMorC T U) :
    (f.comp g).comp h = f.comp (g.comp h) := dynamicCategory.assoc f g h

/-- Bind fiber equality to the actual factorized pushforward. -/
theorem reduction_compatible {X Y E V : Type} (β : X → Y)
    (p : X → E → V) (q : Y → E → V) (x x' : X) (e : E)
    (hx : p x e = q (β x) e) (hx' : p x' e = q (β x') e)
    (h : β x = β x') : p x e = p x' e := by
  rw [hx, hx', h]

noncomputable def tensorLeft (n m : ℕ) : (Fin (n+m) → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd m i)
noncomputable def tensorRight (n m : ℕ) : (Fin (n+m) → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd n i)
noncomputable def DynObjC.tensor (S T : DynObjC) : DynObjC := ⟨S.n + T.n, S.m + T.m, fun x e => Fin.append (S.f (tensorLeft _ _ x) (tensorLeft _ _ e)) (T.f (tensorRight _ _ x) (tensorRight _ _ e)), fun x => S.dom (tensorLeft _ _ x) ∧ T.dom (tensorRight _ _ x)⟩
noncomputable def DynMorC.tensor {S T U V : DynObjC} (a : DynMorC S T) (b : DynMorC U V) : DynMorC (S.tensor U) (T.tensor V) where
  alpha := fun x => Fin.append (a.alpha (tensorLeft _ _ x)) (b.alpha (tensorRight _ _ x))
  alpha_env := fun e => Fin.append (a.alpha_env (tensorLeft _ _ e)) (b.alpha_env (tensorRight _ _ e))
  jac := fun x => ContinuousLinearMap.pi (Fin.append (fun i => (ContinuousLinearMap.proj i).comp ((a.jac ⟨tensorLeft _ _ x.val, x.property.1⟩).comp (tensorLeft _ _))) (fun i => (ContinuousLinearMap.proj i).comp ((b.jac ⟨tensorRight _ _ x.val, x.property.2⟩).comp (tensorRight _ _))))
  maps := by intro x hx; simpa [DynObjC.tensor, tensorLeft, tensorRight] using And.intro (a.maps _ hx.1) (b.maps _ hx.2)
  deriv := by
    intro x hx; apply hasFDerivAt_pi.mpr; intro i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp only [Fin.append_left, Fin.append_right]
    · exact (hasFDerivAt_apply j _).comp x ((a.deriv _ hx.1).comp x (tensorLeft _ _).hasFDerivAt)
    · exact (hasFDerivAt_apply j _).comp x ((b.deriv _ hx.2).comp x (tensorRight _ _).hasFDerivAt)
  commutes := by
    intro x hx e
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [DynObjC.tensor, tensorLeft, tensorRight] using congrFun (a.commutes _ hx.1 (tensorLeft _ _ e)) j
    · simpa [DynObjC.tensor, tensorLeft, tensorRight] using congrFun (b.commutes _ hx.2 (tensorRight _ _ e)) j

theorem DynMorC.tensor_id (S T : DynObjC) :
    (DynMorC.id S).tensor (DynMorC.id T) = DynMorC.id (S.tensor T) := by
  apply DynMorC.ext <;> funext x i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [DynMorC.tensor, DynMorC.id, tensorLeft, tensorRight]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [DynMorC.tensor, DynMorC.id, tensorLeft, tensorRight]

theorem DynMorC.interchange {S T U V W X : DynObjC} (a : DynMorC S T) (b : DynMorC U V) (c : DynMorC T W) (d : DynMorC V X) : (a.tensor b).comp (c.tensor d) = (a.comp c).tensor (b.comp d) := by
  apply DynMorC.ext <;> funext x <;> simp [DynMorC.tensor, DynMorC.comp, tensorLeft, tensorRight]

end FormalGen
