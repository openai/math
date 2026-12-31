module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith

/-!
Certificate to promote nested depth offers to variable-depth fees:
an endpoint quote is dominated by a fee, which itself is bounded by
the supremum of the path to that endpoint. The latter bound passes
through ultralimits given a uniform upper slope bound.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bay

open Filter
open scoped Topology

variable {X : Type*}

structure Tick (T : ℝ) (f : ℝ → X → ℝ) (g : X → ℝ) : Prop where
  le : f T ≤ g
  sup (x : X) (a : ℝ) : a < g x → ∃ t ∈ Set.Icc 0 T, a < f t x
  rises : ∃ k : ℝ, ∀ (x : X) ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T →
    f t x ≤ f s x + k*(t-s)

variable {f : ℝ → X → ℝ} {T : ℝ} {g : X → ℝ}

theorem Tick.bound (e : Tick T f g) (k : ℝ)
    (hk : ∀ t ∈ Set.Icc 0 T, ∀ x, f t x ≤ k) (x) : g x ≤ k := by
  by_contra! h
  obtain ⟨t, ht, hx⟩ := e.sup x _ h
  exact hx.not_ge (hk t ht x)

theorem Tick.lim {Y : Type*} (U : Ultrafilter Y) (x : Y → X)
    (e : Tick T f g) {F : ℝ → ℝ} {b : ℝ}
    (hf : ∀ t ∈ Set.Icc 0 T, Tendsto (fun i => f t (x i)) U (𝓝 (F t)))
    (hg : Tendsto (fun i => g (x i)) U (𝓝 b)) (a : ℝ) (ha : a < b) :
    ∃ t ∈ Set.Icc 0 T, a < F t := by
  classical
  obtain ⟨k, hk⟩ := e.rises
  obtain ⟨c, hac, hc⟩ := exists_between ha
  have hm : ∀ᶠ i in (U : Filter Y), ∃ t ∈ Set.Icc 0 T, c < f t (x i) :=
    (hg.eventually (lt_mem_nhds hc)).mono fun i => e.sup _ _
  obtain ⟨t, ht⟩ := eventually_iff_exists_mem.mp hm
  rcases ht with ⟨tmem, h⟩
  choose! s hs hx using h
  have hz : ∀ᶠ i in (U : Filter Y), s i ∈ Set.Icc 0 T ∧ c < f (s i) (x i) :=
    mem_of_superset tmem (fun i hi => ⟨hs i hi, hx i hi⟩)
  obtain ⟨u, hu, lim⟩ := isCompact_iff_ultrafilter_le_nhds.mp
    (isCompact_Icc (a := 0) (b := T)) (U.map s) (le_principal_iff.mpr
      (hz.mono fun _ h => h.1))
  change Tendsto s U (𝓝 u) at lim
  have hv : ∃ v ∈ Set.Icc 0 u, a + k*(u-v) < c ∧ ∀ᶠ i in (U : Filter Y), v ≤ s i := by
    rcases hu.1.eq_or_lt with rfl | pos
    · exact ⟨0, ⟨le_rfl, le_rfl⟩, by simpa, hz.mono fun i h => h.1.1⟩
    have tend : Tendsto (fun v => a + k*(u-v)) (𝓝[<] u) (𝓝 a) := by
      simpa only [sub_self, mul_zero, add_zero] using
        tendsto_const_nhds (x := a) |>.add
          (tendsto_const_nhds (x := k) |>.mul
            (tendsto_const_nhds (x := u) |>.sub
              (show Tendsto (fun t => t) (𝓝[<] u) (𝓝 u) from tendsto_id.mono_left nhdsWithin_le_nhds)))
    obtain ⟨v, hv, hvc⟩ := (eventually_mem_set.mpr (Ico_mem_nhdsLT pos) |>.and
      (tend.eventually (gt_mem_nhds hac))).exists
    exact ⟨v, ⟨hv.1, hv.2.le⟩, hvc, lim.eventually (le_mem_nhds hv.2)⟩
  obtain ⟨v, vu, vc, vle⟩ := hv
  have hv : v ∈ Set.Icc 0 T := ⟨vu.1, vu.2.trans hu.2⟩
  refine ⟨v, hv, ?_⟩
  suffices c ≤ F v + k*(u-v) by linarith
  apply ge_of_tendsto ((hf v hv).add
    (tendsto_const_nhds.mul (lim.sub tendsto_const_nhds)))
  filter_upwards [vle,hz] with i hi gi
  exact gi.2.le.trans (hk _ vu.1 hi gi.1.2)

end OAI.NumberTheory.Langlands.LatticeModifications.Bay
