import Dyn

open FormalGen
noncomputable section
namespace DynamicTests

def driven : DynObjC where
  n := 1
  m := 1
  f := fun _ e => e
  dom := fun x => 0 < x 0

def scale (k : ℝ) (hk : 0 < k) : DynMorC driven driven where
  alpha := fun x => k • x
  alpha_env := fun e => k • e
  jac := fun _ => k • ContinuousLinearMap.id ℝ driven.State
  maps := by intro x hx; exact mul_pos hk hx
  deriv := fun x _ => (k • ContinuousLinearMap.id ℝ driven.State).hasFDerivAt
  commutes := fun _ _ _ => rfl

theorem scale_identity : scale 1 (by norm_num) = DynMorC.id driven := by
  apply DynMorC.ext <;> funext x <;> simp [scale, DynMorC.id]

theorem scale_composition :
    (scale 2 (by norm_num)).comp (scale 3 (by norm_num)) = scale 6 (by norm_num) := by
  apply DynMorC.ext <;> funext x i <;> simp [scale, DynMorC.comp] <;> ring

theorem scale_tensor (x y : ℝ) :
    ((scale 2 (by norm_num)).tensor (scale 3 (by norm_num))).alpha ![x, y] =
      ![2*x, 3*y] := by
  funext i
  fin_cases i <;> rfl

theorem tensor_interchange :
    ((scale 2 (by norm_num)).tensor (scale 3 (by norm_num))).comp
      ((scale 3 (by norm_num)).tensor (scale 2 (by norm_num))) =
    ((scale 2 (by norm_num)).comp (scale 3 (by norm_num))).tensor
      ((scale 3 (by norm_num)).comp (scale 2 (by norm_num))) :=
  DynMorC.interchange _ _ _ _

def singleton : DynObjC where
  n := 1
  m := 0
  f := fun _ _ => fun _ => 1
  dom := fun x => x = 0

def unitField : DynObjC where
  n := 1
  m := 0
  f := fun _ _ => fun _ => 1

theorem singleton_nonempty : ∃ x, singleton.dom x := ⟨0, rfl⟩

theorem reject_constant_map :
    ¬ ∃ a : DynMorC singleton unitField, a.alpha = fun _ => 0 := by
  rintro ⟨a, ha⟩
  have hd := a.deriv 0 rfl
  rw [ha] at hd
  have hj := hd.unique (hasFDerivAt_const (0 : unitField.State) 0)
  have hc := a.commutes 0 rfl Fin.elim0
  rw [hj] at hc
  have bad := congrFun hc (0 : Fin 1)
  change (0 : ℝ) = 1 at bad
  exact zero_ne_one bad

end DynamicTests
