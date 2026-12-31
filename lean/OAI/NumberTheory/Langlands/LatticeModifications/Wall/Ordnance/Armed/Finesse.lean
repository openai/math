module

public import Mathlib.Topology.LocallyConstant.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallArm

/-!
# Distinguishing labels at several marks
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Armed

open Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S} [ScreenAPI R] (h : A.Armed)

include h

lemma see (b : Badge S R.home) {U : Set A.D.Stone} (hu : IsClopen U) :
    ∀ᶠ X : A.Rig in atTop, ∀ d d',
      X.r.pick b.inspector d = X.r.pick b.inspector d' → (d ∈ U ↔ d' ∈ U) := by
  obtain ⟨Y,hy⟩ := h.window b (A.D.plaques.diagram_preimage_mem hu)
  filter_upwards [eventually_ge_atTop Y] with X hx d d' e
  rw [← A.D.plaques.extend_preimage_diagram hu]
  exact hy.mono (Rig.screen_le hx) d d' e


omit [ScreenAPI R] in
lemma finesseInhabited : Nonempty A.Rig := h.policy.inhabited

omit [ScreenAPI R] in
lemma finesse_neBot : (atTop : Filter A.Rig).NeBot := by
  have := h.finesseInhabited
  have : IsDirectedOrder A.Rig := ⟨h.upper⟩
  infer_instance

lemma see_many {ι : Type*} [Finite ι] (b : ι → Badge S R.home)
    {U : ι → Set A.D.Stone} (hu : ∀ i, IsClopen (U i)) :
    ∃ X : A.Rig, ∀ i d d',
      X.r.pick (b i).inspector d = X.r.pick (b i).inspector d' → (d ∈ U i ↔ d' ∈ U i) := by
  have := h.finesse_neBot
  exact (eventually_all.mpr (fun i => h.see (b i) (hu i))).exists


lemma see_lc (b : Badge S R.home) {β : Type*} (f : LocallyConstant A.D.Stone β) :
    ∀ᶠ X : A.Rig in atTop, ∀ d d',
      X.r.pick b.inspector d = X.r.pick b.inspector d' → f d = f d' := by
  have : Finite (Set.range f) := f.range_finite.to_subtype
  have H (y : Set.range f) := h.see b (f.isLocallyConstant.isClopen_fiber y.val)
  filter_upwards [eventually_all.mpr H] with X hx d d' e
  exact (hx (Set.rangeFactorization f d') d d' e).mpr rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Armed
