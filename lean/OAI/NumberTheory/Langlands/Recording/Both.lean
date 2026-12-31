module

public import OAI.NumberTheory.Langlands.Recording.Record
public import Mathlib.Order.Extension.Linear

/-! Record of binary outcomes at both ends. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Recording

@[ext]
structure Both (I : Type) where
  left : I → Bool
  right : I → Bool
  deriving Inhabited

namespace Both

variable {I S : Type}

def equiv (I : Type) : Both I ≃ (I → Bool) × (I → Bool) where
  toFun z := (z.left, z.right)
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite I] : Fintype (Both I) := by
  have : Finite (Both I) := Finite.of_equiv _ (equiv I).symm
  exact Fintype.ofFinite _

instance : LinearOrder (Both I) :=
  LinearOrder.lift' (fun z => toLinearExtension (equiv I z)) (equiv I).injective

lemma mono {z y : Both I} (hl : z.left ≤ y.left) (hr : z.right ≤ y.right) : z ≤ y :=
  toLinearExtension.monotone (show equiv I z ≤ equiv I y from ⟨hl, hr⟩)

open Equiv

def ask (p : Perm I) (l : I → Bool) : Both I := ⟨l, fun j => l (p.symm j)⟩

def label (p : S → Perm I) : Record.Label S I Bool (Both I) :=
  fun s => ask (p s)

lemma ordered (p : S → Perm I) : Record.Ordered (label p) where
  mono _ _ _ h := Both.mono h (fun _ => h _)
  inj _ _ _ h := congrArg left h

variable {p : S → Perm I} {z : Both I}

lemma left_eq (a : Record.Fiber (label p) z) :
    z.left = a.1.2 :=
  congrArg left a.2.symm

lemma right_eq (a : Record.Fiber (label p) z) (i : I) :
    z.right (p a.1.1 i) = a.1.2 i := by
  have : z.right = fun j => a.1.2 ((p a.1.1).symm j) := congrArg right a.2.symm
  simp only [this, Equiv.symm_apply_apply]

lemma agree (a : Record.Fiber (label p) z) (i : I) :
    z.right (p a.1.1 i) = z.left i := by rw [right_eq a, left_eq a]

lemma ask_eq_iff {q : Perm I} {l : I → Bool} :
    ask q l = z ↔ z.left = l ∧ ∀ i, z.right (q i) = l i := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun i => congrArg l (q.symm_apply_apply i)⟩
  · rintro ⟨hl,hr⟩
    refine Both.ext hl.symm (funext fun j => ?_)
    exact (hr (q.symm j)).symm.trans (congrArg _ (q.apply_symm_apply j))

end Both
end OAI.NumberTheory.Langlands.Recording
