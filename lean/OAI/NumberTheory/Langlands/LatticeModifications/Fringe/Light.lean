module

public import OAI.NumberTheory.Langlands.AG.QC.Line.PowSec
public import OAI.NumberTheory.Langlands.AG.SpaceBase

/-!
# Separating by sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space QC CategoryTheory

variable {k : Type} [Field k] {X : Space k}

abbrev Dot (X : Space k) := X (baseAlg k)
abbrev Note (H : Line X) := H.sheaf.Sec

/-- Enough sections covering and separating classes by their zero sets. -/
def Lit (H : Line X) (E : Dot X → Dot X → Prop) : Prop :=
  ∀ x y : Dot X, ∃ s : Note H,
    s.eval x ≠ 0 ∧ (∀ z w, E z w → (s.eval z = 0 ↔ s.eval w = 0)) ∧ (¬ E x y → s.eval y = 0)

def pivot (H : Line X) (x : Dot X) : H.Frame x :=
  Classical.choice (Line.Frame.nonempty H x)

variable {H : Line X}

def val (s : Note H) (x : Dot X) : k :=
  (pivot H x).coeff (s.eval x)

theorem val_zero (s : Note H) (x : Dot X) : val s x = 0 ↔ s.eval x = 0 := by
  change (pivot H x).coeffL _ = 0 ↔ _
  exact map_eq_zero_iff _ (LinearEquiv.injective _)

/-- A pair of sections, the first classwise in its vanishing. -/
structure Ray (H : Line X) (E : Dot X → Dot X → Prop) where
  s : Note H
  t : Note H
  sync : ∀ x y, E x y → (val s x = 0 ↔ val s y = 0)

namespace Ray

variable {E : Dot X → Dot X → Prop}

def Sees (r : Ray H E) (x y : Dot X) : Prop :=
  val r.s x * val r.t y ≠ val r.t x * val r.s y

theorem aim (h : Lit H E) (x y) :
    ∃ r : Ray H E, val r.s x ≠ 0 ∧ (¬ E x y → r.Sees x y) := by
  obtain ⟨s,hx,hs,hy⟩ := h x y
  obtain ⟨t,ht,-⟩ := h y y
  have h0 := mt (val_zero s x).mp hx
  refine ⟨⟨s,t,?_⟩,h0,?_⟩
  · intros; rw [val_zero,val_zero]; exact hs _ _ ‹_›
  · intro h
    show val s x * val t y ≠ val t x * val s y
    rw [(val_zero _ _).mpr (hy h), mul_zero]
    exact mul_ne_zero h0 (mt (val_zero _ _).mp ht)

end Ray

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
