module
import OAI.NumberTheory.Langlands.TriCat.TriAPI

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Paired

/-!
# Filtered batches
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open CategoryTheory DG


open scoped ZeroObject

section

variable {C : TriCat.{0}}

/-- Extension-replete hull of a collection. -/
inductive Batch (p : C → Prop) : C → Prop where
| zero : Batch p 0
| item {X} (h : p X) : Batch p X
| mid {X Y Z} (e : C.ext X Y Z) (x : Batch p X) (z : Batch p Z) : Batch p Y

namespace Batch

variable {p q : C → Prop} {X Y : C}

lemma iso (x : Batch p X) (e : X ≅ Y) : Batch p Y :=
  mid ((C.id₁ X).ext.of_iso (.refl _) e (.refl _)) x zero

lemma mono (x : Batch p X) (h : p ≤ q) : Batch q X := by
  induction x with
  | zero => exact zero
  | item w => exact item (h _ w)
  | mid e _ _ a b => exact mid e a b

lemma stable (x : Batch p X) (s : C.Stable q) (h : p ≤ q) : q X := by
  induction x with
  | zero => exact s.zero
  | item w => exact h _ w
  | mid e _ _ a b => exact s.mid e a b

end Batch

/-- Cells available per tick (tick n = transition from n to n+1). -/
structure Pantry (C : TriCat.{0}) where
  stock : ℕ → C → Prop

namespace Pantry

variable (d : Pantry C) {X : C}

abbrev portion (n) := Batch (d.stock n)

abbrev stored (n : ℕ) := Batch (fun X => ∃ k, k < n ∧ d.stock k X)

lemma stored_next {n} (h : d.stored n X) : d.stored (n+1) X :=
  h.mono (by rintro _ ⟨k,e,w⟩; exact ⟨k,by omega,w⟩)

lemma portion_stored {n} (h : d.portion n X) : d.stored (n+1) X :=
  h.mono (fun _ w => ⟨n,by omega,w⟩)

end Pantry

end

namespace Pantry

variable {R M : DGCat.{0}} [Stable R] [Stable M]
variable (d : Pantry R.triCat)

def Fresh (F : Enh R M) : Prop :=
  ∀ n k, k < n → ∀ X Y, d.stock n X → d.stock k Y → Paired F X Y

def FreshTo (F : Enh R M) (Y : ℕ ⥤ R.Obj) : Prop :=
  ∀ n X, d.stock n X → ∀ k, Paired F X (Y.obj k)

variable [StrictifyLaw] {d} {F : Enh R M}

lemma Fresh.pair (h : d.Fresh F) {n X Y} (x : d.portion n X) (y : d.stored n Y) :
    Paired F X Y := by
  apply x.stable (paired_stable F Y).2
  intro X a
  apply y.stable (paired_stable F X).1
  rintro _ ⟨k,l,b⟩
  exact h n k l _ _ a b

lemma FreshTo.bij {Y} (h : d.FreshTo F Y) {n X} (x : d.stored n X) (k) :
    BijHom F.h X (Y.obj k) := by
  apply Paired.bij
  apply x.stable (paired_stable F _).2
  rintro _ ⟨i,_,w⟩
  exact h i _ w k

end Pantry

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
