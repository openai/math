module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatFrob

/-!
# Marked chains

A rational marking puts the Frobenius operator in standard form.
A marked chain runs from `F(X)` to `X`, a lattice at bounded
distance from the standard lattice.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k}
variable {σ : Equiv.Perm E}
variable {u v w : List (Step n E)} {X : Space k}

variable (p k n E) in
/-- Closed ball around the standard lattice. -/
def ball (a : ℕ) : Subsp (latSpace p k n E) where
  mem x := Within a x (latSpace.std p n E _)
  map φ _ h := by
    simpa only [latSpace.map_std] using h.map (latSpace.shrinkHom_map φ)

variable (σ) in
/-- Characteristic conditions of a marked chain. -/
structure IsMarked (x : chain p k w A) : Prop where
  equation : x.src = (latSpace.F p k n 1 σ).app x.tgt
  finite : Commens x.tgt (latSpace.std p n E A)

lemma IsMarked.map {x : chain p k w A} (h : IsMarked σ x) (φ : A ⟶ B) :
    IsMarked σ ((chain p k w).map φ x) where
  equation := by rw [chain.map_src, chain.map_tgt, h.equation, Hom.naturality]
  finite := by
    rw [chain.map_tgt]
    simpa only [latSpace.map_std] using h.finite.map (latSpace.shrinkHom_map φ)

variable (p k σ w) in
def markedSub : Subsp (chain p k w) where
  mem := IsMarked σ
  map φ _ h := h.map φ

variable (p k σ w) in
/-- Space of marked chains. -/
abbrev marked : Space k := (markedSub p k σ w).space

namespace marked

variable (p k σ w) in
abbrev forget : marked p k σ w ⟶ chain p k w := (markedSub p k σ w).ι

lemma isMarked (x : marked p k σ w A) : IsMarked σ x.val := x.property

@[reassoc]
lemma equation :
    forget p k σ w ≫ chain.src p k _ =
      forget p k σ w ≫ chain.tgt p k _ ≫ latSpace.F p k n 1 σ :=
  Space.hom_ext fun _ x => (isMarked x).equation

variable (p k σ w) in
/-- Bounded closed piece of the marked space. -/
def piece (a : ℕ) : Subsp (marked p k σ w) :=
  (ball p k n E a).preimage (forget p k σ w ≫ chain.tgt p k _)

lemma piece_mem (a : ℕ) (x : marked p k σ w A) :
    (piece p k σ w a).mem x ↔ Within a x.val.tgt (latSpace.std p n E A) := Iff.rfl

lemma piece_mono : Monotone (piece p k σ w) :=
  fun _ _ h _ _ hx => Within.mono hx h

lemma piece_covers (x : marked p k σ w A) :
    ∃ a, (piece p k σ w a).mem x :=
  (isMarked x).finite

end marked

variable (p k σ w) in
abbrev bounded (a : ℕ) : Space k := (marked.piece p k σ w a).space

end OAI.NumberTheory.Langlands.LatticeModifications
