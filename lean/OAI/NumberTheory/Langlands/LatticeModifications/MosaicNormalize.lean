module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Boundary
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.StepAt
public import OAI.NumberTheory.Langlands.LatticeModifications.Inverts.Shift
public import OAI.NumberTheory.Langlands.LatticeModifications.DownPath.Down

import OAI.NumberTheory.Langlands.LatticeModifications.ReverseIff

/-! # Normalizing a path on a mosaic -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Pointwise

variable {R B V : Type} [CommRing R] [CommRing B] [AddCommGroup V] [Module R V]
variable {n : ℕ} {E : Type} {w : List (Step n E)}
variable {z : R} {π : R →+* B}

namespace Mosaic

abbrev Placements (w : List (Step n E)) (A : Type) := Fin (w.length+1) → E → A

/-- Rank condition at all vertices. -/
def Ranks (X : Placements w (Submodule R V)) : Prop :=
  ∀ v e, HasRank R (X v e) n

/-- The chain follows the word. -/
structure Follows (z : R) (π : R →+* B) (X : Placements w (Submodule R V)) : Prop where
  ranks : Ranks X
  edge (i : Fin w.length) (e : E) :
    Step.At (IsModification z π) (w.get i) e (X i.castSucc e) (X i.succ e)

end Mosaic

open Mosaic

namespace Polygon

variable (b : Polygon w)

/-- Denormalization shift. -/
def power (v : b.Vertex) : ℤ :=
  exponent w b.factor (b.vertex 0) - b.offset v

lemma power_zero : b.power 0 = exponent w b.factor (b.vertex 0) := by simp [power]

lemma power_succ (i : b.Edge) : b.power i.succ = b.power i.castSucc - b.correction i := by
  rw [power, power, offset_succ]; omega

lemma power_last (a : Mosaic w) (hb : b ∈ a.blocks) :
    b.power (Fin.last _) = exponent w b.factor (b.vertex (Fin.last _)) - 1 := by
  rw [power, a.exponent_vertex_last hb]; omega

/-- Normalize the steps in a polygon to downward modifications. -/
def normPath (h : Inverts z V) (X : Placements w (Submodule R V)) (v : b.Vertex) :=
  h.shift (-b.power v) (X (b.vertex v) b.factor)

/-- This polygon returns up to its prescribed central translation. -/
def Returns (h : Inverts z V) (X : Placements w (Submodule R V)) : Prop :=
  b.normPath h X (Fin.last _) = z • b.normPath h X 0

variable (H : Leg z π) (h : Inverts z V) {X : Placements w (Submodule R V)}

lemma shift_normPath (v : b.Vertex) :
    h.shift (b.power v) (b.normPath h X v) = X (b.vertex v) b.factor :=
  h.shift_shift_neg ..

lemma rank_normPath (hr : Ranks X) (v : b.Vertex) : HasRank R (b.normPath h X v) n :=
  h.rank_shift _ (hr ..)

include H in
lemma norm_step (hr : Ranks X) (i : b.Edge) :
    IsModification z π (b.wt i) (b.normPath h X i.castSucc) (b.normPath h X i.succ) ↔
      Step.At (IsModification z π) (w.get (b.edge i)) b.factor
        (X (b.edge i).castSucc b.factor) (X (b.edge i).succ b.factor) := by
  refine Iff.trans (b := Step.At (IsModification z π) (b.step i) b.factor
    (X (b.vertex i.castSucc) b.factor) (X (b.vertex i.succ) b.factor)) ?_ ?_
  · unfold normPath
    rw [show -b.power i.succ = -b.power i.castSucc + b.correction i by
        rw [power_succ]; omega,
      h.shift_add, h.mod_shift]
    by_cases he : (b.step i).factor = b.factor
    · cases hd : (b.step i).down
      · rw [Step.at_up _ he hd, b.wt_up he hd, b.correction_up he hd, h.shift_one]
        exact isModification_reverse_iff H h (hr ..) (hr ..) (b.step i).rank_le
      · rw [Step.at_down _ he hd, b.wt_down he hd, b.correction_down hd, h.shift_zero]
    · rw [Step.at_idle _ he, b.wt_other he, b.correction_other he, h.shift_zero,
        isModification_zero H]
  · rw [step, vertex_castSucc, vertex_succ]
    split
    · rfl
    · rw [Step.at_rev]


end Polygon

namespace Mosaic

/-- All polygons return. -/
def Returns (a : Mosaic w) (h : Inverts z V) (X : Placements w (Submodule R V)) : Prop :=
  ∀ b ∈ a.blocks, Polygon.Returns b h X

/-- The path is the prescribed translate of L at each boundary. -/
def Boundaries (a : Mosaic w) (h : Inverts z V) (L : E → Submodule R V)
    (X : Placements w (Submodule R V)) : Prop :=
  ∀ e v, a.Boundary e v → X v e = h.shift (exponent w e v) (L e)

variable (H : Leg z π) {h : Inverts z V} {X : Placements w (Submodule R V)}
    {a : Mosaic w} {L : E → Submodule R V}

lemma Boundaries.zero (hb : a.Boundaries h L X) : X 0 = L :=
  funext fun e => by rw [hb _ _ (a.boundary_zero e), exponent_zero, h.shift_zero]

lemma Boundaries.last (hb : a.Boundaries h L X) : X (Fin.last _) = L :=
  funext fun e => by rw [hb _ _ (a.boundary_last e), a.exponent_last, h.shift_zero]

lemma vertex_start (b : Polygon w) :
    X (b.vertex 0) b.factor = h.shift (exponent w b.factor (b.vertex 0)) (L b.factor) ↔
      b.normPath h X 0 = L b.factor := by
  rw [← b.shift_normPath h (X := X), b.power_zero, (h.shift_injective _).eq_iff]

lemma vertex_end {b} (hb : b ∈ a.blocks) :
    X (b.vertex (Fin.last _)) b.factor =
        h.shift (exponent w b.factor (b.vertex (Fin.last _))) (L b.factor) ↔
      b.normPath h X (Fin.last _) = z • L b.factor := by
  have e := eq_sub_iff_add_eq.mp (b.power_last a hb)
  rw [← b.shift_normPath h (X := X), ← e, h.shift_add, (h.shift_injective _).eq_iff, h.shift_one]

lemma Boundaries.norm_zero (hx : a.Boundaries h L X) {b} (hb : b ∈ a.blocks) :
    b.normPath h X 0 = L b.factor :=
  (vertex_start _).mp (hx _ _ (a.boundary_start hb))

lemma Boundaries.norm_last (hx : a.Boundaries h L X) {b} (hb : b ∈ a.blocks) :
    b.normPath h X (Fin.last _) = z • L b.factor :=
  (vertex_end hb).mp (hx _ _ (a.boundary_end hb))

lemma Boundaries.returns (hx : a.Boundaries h L X) : a.Returns h X :=
  fun _ hb => by rw [Polygon.Returns, hx.norm_zero hb, hx.norm_last hb]

lemma Returns.boundaries (hx : a.Returns h X) (f : Follows z π X) (hz : X 0 = L) :
    a.Boundaries h L X := by
  unfold Boundaries
  apply boundary_induction
  · intro e; rw [hz, exponent_zero, h.shift_zero]
  · intro e i ne ih
    rw [← (Step.at_idle _ ne).mp (f.edge i e), exponent_idle ne, ih]
  · intro b hb
    rw [vertex_start, vertex_end hb, hx b hb, ← h.shift_one, ← h.shift_one,
      (h.shift_injective _).eq_iff]

include H

lemma Follows.normPath (h : Inverts z V) (f : Follows z π X) (b : Polygon w) :
    DownPath z π b.wt (b.normPath h X) :=
  fun i => (b.norm_step H h f.ranks i).mpr (f.edge ..)

lemma Boundaries.follows (hx : a.Boundaries h L X) (hr : Ranks X)
    (step : ∀ b ∈ a.blocks, DownPath z π b.wt (b.normPath h X)) :
    Follows z π X := by
  refine ⟨hr, fun i e => ?_⟩
  rcases a.edge_cases e i with ⟨ne, hl, hr⟩ | ⟨b, hb, rfl, hf⟩
  · rw [Step.at_idle _ ne, hx _ _ hl, hx _ _ hr, exponent_idle ne]
  · obtain ⟨j, rfl⟩ := b.exists_edge hf
    exact (b.norm_step H h hr j).mp (step _ hb j)

lemma returns_iff_le (f : Follows z π X) :
    a.Returns h X ↔ ∀ b ∈ a.blocks,
      b.normPath h X (Fin.last _) ≤ z • b.normPath h X 0 :=
  ⟨fun hx b hb => (hx b hb).le, fun l b hb =>
    (f.normPath H h b).returns H
      (by rw [a.total b hb]; exact b.rank_normPath h f.ranks 0)
      (l b hb)⟩

end Mosaic
end OAI.NumberTheory.Langlands.LatticeModifications
