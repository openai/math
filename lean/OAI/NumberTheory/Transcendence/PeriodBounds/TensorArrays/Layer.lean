module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.PresentationComplexity
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Charge

/-!
# Coordinates and layers

Syntax of flags in split coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays

open OAI.NumberTheory.Transcendence.Schanuel.Presentation Matrix

namespace Tablet

variable {X : Type} [Fintype X] [DecidableEq X] (p : Tablet X)

def weight (o : Wheel) (a : p.clay.Ink) : ℝ := o.tally (p.pack a)

abbrev head {Y : Type} [Fintype Y] (p : Tablet (X ⊕ Y)) : Tablet X :=
  p.push _ (Surj.fst X Y)

lemma sol_head {Y : Type} [Fintype Y] (p : Tablet (X ⊕ Y)) (v x) :
    p.head.Sol v x ↔ ∃ w, p.Sol v w ∧ w ∘ Sum.inl = x := by
  simp [head, sol_push]

def projMat (s : Finset X) : Matrix s X ℂ :=
  (1 : Matrix X X ℂ).submatrix Subtype.val id

lemma surj_projMat (s : Finset X) : Surj (projMat s) :=
  Surj.one.rows Subtype.val_injective

abbrev proj (s : Finset X) : Tablet s :=
  p.push _ (surj_projMat s)

lemma sol_proj (s : Finset X) (v y) :
    (p.proj s).Sol v y ↔ ∃ x, p.Sol v x ∧ (fun i : s => x i) = y := by
  unfold proj; rw [sol_push]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [show projMat s *ᵥ x = _ from funext (fun i => congrFun (one_mulVec x) (i : X))]

variable {s t : Finset X}

def splitE (h : Disjoint s t) : ↥(s ∪ t : Finset X) ≃ s ⊕ t :=
  (Set.equivOfEq (Finset.coe_union ..)).trans (Equiv.Set.union (Finset.disjoint_coe.mpr h))

abbrev splitProj (h : Disjoint s t) : Tablet (s ⊕ t) :=
  (p.proj (s ∪ t)).reindex (splitE h)

lemma sol_splitProj (h : Disjoint s t) (v w) :
    (p.splitProj h).Sol v w ↔
      ∃ x, p.Sol v x ∧ (fun i : s => x i) = w ∘ Sum.inl ∧ (fun i : t => x i) = w ∘ Sum.inr := by
  unfold splitProj; rw [sol_reindex, sol_proj]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [← (splitE h).symm.surjective.injective_comp_right.eq_iff]
  simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, funext_iff,
    Sum.forall]
  rfl

abbrev layer (h : Disjoint s t) : Tablet t := (p.splitProj h).fiber

lemma sol_layer (h : Disjoint s t) (v y) :
    (p.layer h).Sol v y ↔
      ∃ x, p.Sol v x ∧ (fun i : s => x i) = 0 ∧ (fun i : t => x i) = y :=
  (sol_fiber ..).trans (p.sol_splitProj ..)

end Tablet

variable {ι : Type} {m : ValuedScale ι} {d : Bulk ι} {X : Frame ι}
  {p : ∀ i, Tablet (X i)}

abbrev part (X : Frame ι) (s : ∀ i, Finset (X i)) : Frame ι :=
  .mk fun i => ↥(s i)

lemma Tray.proj (t : Tray m d X p) (s) :
    Tray m d (part X s) (fun i => (p i).proj (s i)) :=
  t.push _ _ _ (fun _ => InMat.one.submatrix _ _)

lemma Tray.layer (t : Tray m d X p) {s u : ∀ i, Finset (X i)}
    (h : ∀ i, Disjoint (s i) (u i)) :
    Tray m d (part X u) (fun i => (p i).layer (h i)) :=
  ((t.proj _).reindex ((part X s).sum (part X u)) (fun i => Tablet.splitE (h i))).fiber

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays
