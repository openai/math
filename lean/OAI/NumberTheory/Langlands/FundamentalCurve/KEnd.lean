module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import OAI.NumberTheory.Langlands.AbelEnd
public import Mathlib.Algebra.Algebra.Equiv

/-!
# Endomorphism algebras with scalar action

`KEnd s X` is a type alias for `Mor X X` parametrized in addition by the
scalar system `s`. This carries a canonical algebra structure.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

variable {k : Type} {C : Ac.{0}}
  (s : k → (X : C) → Mor X X)

/-- Alias to keep track of scalar system. -/
def KEnd (_s : k → (X : C) → Mor X X) (X : C) := Mor X X

namespace KEnd

variable {s} {X : C}

instance : Ring (KEnd s X) := inferInstanceAs (Ring (Mor X X))

def hom : KEnd s X ≃+* Mor X X := RingEquiv.refl _

@[ext]
lemma ext {x y : KEnd s X} (h : hom x = hom y) : x = y :=
  hom.injective h

lemma hom_mul (x y : KEnd s X) :
    hom (x * y) = hom y ≫ₐ hom x := rfl

end KEnd

variable [Field k]

class KAction (s : k → (X : C) → Mor X X) : Prop where
  one (X) : s 1 X = aid X
  mul (a b X) : s (a*b) X = s b X ≫ₐ s a X
  add (a b X) : s (a+b) X = s a X + s b X
  nat {X Y : C} (a) (f : Mor X Y) : s a X ≫ₐ f = f ≫ₐ s a Y

variable [KAction s]

namespace KEnd

def scalar (X : C) : k →+* KEnd s X where
  toFun a := s a X
  map_one' := KAction.one (s := s) X
  map_mul' a b := KAction.mul (s := s) a b X
  map_zero' := by
    change s 0 X = 0
    simpa using (KAction.add (s := s) 0 0 X).symm
  map_add' a b := KAction.add (s := s) a b X

instance (X : C) : Algebra k (KEnd s X) :=
  (scalar s X).toAlgebra' fun a x => (KAction.nat (s := s) a (hom x)).symm

variable {s} {X : C}

@[simp] lemma hom_algebraMap (a : k) : hom (algebraMap k (KEnd s X) a) = s a X := rfl

end KEnd

namespace KEnd
variable {X Y : C}

/-- Conjugation. -/
def conj (e : IsoA X Y) : KEnd s X ≃ₐ[k] KEnd s Y where
  toFun x := hom.symm (e.inv ≫ₐ hom x ≫ₐ e.hom)
  invFun y := hom.symm (e.hom ≫ₐ hom y ≫ₐ e.inv)
  left_inv x := by simp
  right_inv y := by simp
  map_mul' x y := by apply ext; simp only [RingEquiv.apply_symm_apply, hom_mul]; simp
  map_add' x y := by simp [Mor.add_seq, Mor.seq_add]
  commutes' a := by
    apply ext
    simp only [RingEquiv.apply_symm_apply, hom_algebraMap]
    rw [KAction.nat a e.hom]
    simp

lemma hom_conj (e : IsoA X Y) (x : KEnd s X) :
    hom (conj s e x) = e.inv ≫ₐ hom x ≫ₐ e.hom := rfl

end KEnd

variable [SemTensor C]

class KTensor (s : k → (X : C) → Mor X X) : Prop where
  left (a X Y) : s a X ▷ₐ Y = s a (X ⊗ₒ Y)

variable [KTensor s]

lemma KTensor.right (a X Y) : X ◁ₐ s a Y = s a (X ⊗ₒ Y) := by
  have h := tBraid_nat (s a Y) (aid X)
  rw [KTensor.left, KAction.nat] at h
  simpa using congrArg ((tBraid Y X).inv ≫ₐ ·) h.symm

namespace KEnd

/-- Left inclusion. -/
def left (X Y : C) : KEnd s X →ₐ[k] KEnd s (X ⊗ₒ Y) where
  __ := (tRight Y).endHom X
  commutes' a := KTensor.left (s := s) a X Y

/-- Right inclusion. -/
def right (X Y : C) : KEnd s Y →ₐ[k] KEnd s (X ⊗ₒ Y) where
  __ := (tLeft X).endHom Y
  commutes' a := KTensor.right s a X Y

variable {s} {X Y : C}

lemma hom_left (Y) (x : KEnd s X) :
    hom (left s X Y x) = hom x ▷ₐ Y := rfl

lemma hom_right (X) (y : KEnd s Y) :
    hom (right s X Y y) = X ◁ₐ hom y := rfl

lemma hom_left_mul_right (x : KEnd s X) (y : KEnd s Y) :
    hom (left s X Y x * right s X Y y) = hom x ⊗ₐ hom y :=
  wl_seq_wr ..

lemma commute (x : KEnd s X) (y : KEnd s Y) :
    Commute (left s X Y x) (right s X Y y) :=
  ext ((hom_left_mul_right x y).trans (wr_seq_wl ..).symm)
