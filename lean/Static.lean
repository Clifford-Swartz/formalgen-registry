import Mathlib.CategoryTheory.DiscreteCategory
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Types.Symmetric

namespace FormalGen

open CategoryTheory CategoryTheory.MonoidalCategory

/-- The parameter space is fixed. Each fiber is an admissible set. -/
abbrev StaticFamily (P : Type) := Discrete P ⥤ Type

namespace StaticFamily

def ofFamily {P : Type} (A : P → Type) : StaticFamily P := Discrete.functor A

def ofMap {P : Type} {A B : P → Type} (f : ∀ p, A p → B p) :
    ofFamily A ⟶ ofFamily B := Discrete.natTrans fun p => f p.as

theorem ofMap_id {P : Type} (A : P → Type) :
    ofMap (fun p => id (α := A p)) = 𝟙 (ofFamily A) := rfl

theorem ofMap_comp {P : Type} {A B C : P → Type}
    (f : ∀ p, A p → B p) (g : ∀ p, B p → C p) :
    ofMap (fun p => g p ∘ f p) = ofMap f ≫ ofMap g := rfl

theorem ofMap_eq {P : Type} {A B : P → Type} {f g : ∀ p, A p → B p}
    (h : ∀ p x, f p x = g p x) : ofMap f = ofMap g := by
  apply NatTrans.ext
  funext p x
  exact h p.as x

/-- Ambient products retain one common parameter value. -/
def product {P : Type} (A B : StaticFamily P) : StaticFamily P := A ⊗ B

theorem product_fiber {P : Type} (A B : P → Type) (p : P) :
    (product (ofFamily A) (ofFamily B)).obj ⟨p⟩ = (A p × B p) := rfl

def copy {P : Type} (A : P → Type) :
    ofFamily A ⟶ product (ofFamily A) (ofFamily A) :=
  Discrete.natTrans fun _ x => (x, x)

def discard {P : Type} (A : P → Type) : ofFamily A ⟶ ofFamily (fun _ => PUnit) :=
  ofMap fun _ _ => PUnit.unit

def monoidal (P : Type) : MonoidalCategory (StaticFamily P) := inferInstance
def symmetric (P : Type) : SymmetricCategory (StaticFamily P) := inferInstance

end StaticFamily
end FormalGen
