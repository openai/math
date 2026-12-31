module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockDefs

/-!
# Margins for finite clocks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData

open Filter Topology

variable {Leg : Type} [Finite Leg] {c : ClockData Leg} {t : c.Color}

omit [Finite Leg] in
private lemma diff (i j : c.Jump) {b : ℝ} (h : t i - t j < b) :
    ∀ᶠ u in 𝓝 t, u i - u j < b := by
  have hi : ContinuousAt (· i) t := (continuous_apply i).continuousAt
  have hj : ContinuousAt (· j) t := (continuous_apply j).continuousAt
  exact (hi.sub hj) (gt_mem_nhds h)

/-- A finite list of inequalities persists on changing the color slightly. -/
lemma Spread.persistent {b} (h : c.Spread b t) :
    ∀ᶠ u in 𝓝 t, c.Spread b u :=
  eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
    eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      diff _ _ (h ..)

lemma Strict.persistent {l} (h : c.Strict l t) :
    ∀ᶠ u in 𝓝 t, c.Strict l u := by
  have e : ∀ᶠ u in 𝓝 t, ∀ i j, t i < t j → u i < u j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    exact eventually_all.mpr fun hij => isOpen_lt (continuous_apply i)
      (continuous_apply j) |>.mem_nhds hij
  have b : ∀ᶠ u in 𝓝 t, ∀ (i : Leg) j k,
      c.time u (.inl i) j - c.time u (.inl i) k < c.band :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      diff _ _ (h.basic.band_lt ..)
  have a : ∀ᶠ u in 𝓝 t, ∀ i,
      c.time u (.inr i) (1 : Fin 2) - c.time u (.inr i) (0 : Fin 2) < c.auxCap.val :=
    eventually_all.mpr fun i => diff _ _ (h.basic.aux i)
  filter_upwards [e,b,a] with u he hb ha
  exact ⟨⟨fun i _ _ hij => he _ _ (h.basic.mono i hij), hb, ha⟩,
    h.pairwise.imp (fun (h' : c.Before t _ _) i j => he _ _ (h' i j))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
