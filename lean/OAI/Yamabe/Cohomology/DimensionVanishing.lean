module

public import OAI.Yamabe.Cohomology.SupportedCosheaf
public import Mathlib.Topology.GDelta.MetrizableSpace
public import OAI.Yamabe.Cohomology.TraceCharts
import OAI.Yamabe.Cohomology.ConvexCohomology
import Mathlib.Analysis.Convex.Topology

namespace OAI

/-!
# High-degree vanishing for compact supports on manifolds

For compactly supported Alexander–Spanier cochains on any normal Hausdorff
space locally modelled on a real normed space of dimension `d`, we have
exactness in degrees above `d`. Moreover the primitive can be chosen supported
in any neighbourhood of the original support.

This follows from the local computation on convex open sets and Mayer-Vietoris
(with shift up of the intersection term; see `SupportCosheaf.high_mvStable`).
No orientability assumption is needed.
-/

open Set Topology TopologicalSpace

namespace Yamabe.Cohomology.AlexanderSpanier

open Ac

private theorem high_transfer
    {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [NormalSpace X]
    [TopologicalSpace Y] [T2Space Y] [NormalSpace Y]
    {d : ℤ}
    (high : ∀ V, (spread Y).VanishesAbove d V)
    (U : Opens X) (f : C(U, Y)) (hf : IsOpenEmbedding f) :
    (spread X).VanishesAbove d U := by
  intro n hn a ha hp hd
  let i : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : IsOpenEmbedding i := U.isOpen.isOpenEmbedding_subtypeVal
  have range_i : range i = (U : Set X) := Subtype.range_val
  have hs : supp a ⊆ range i := range_i.symm ▸ ha.2
  have hca := ha.1.pull_open hi hs
  obtain ⟨b, hb, hbd⟩ := high ⟨range f, hf.isOpen_range⟩ n hn
    ⟨hca.push hf, cochainComplex.supp_push_subset f _⟩
    ((hp.A_pull i).A_push hf (hca.closed f))
    (by rw [cochainComplex.d_push hf (hca.closed f), cochainComplex.d_pull, hd, map_zero, map_zero])
  have hcb := hb.1.pull_open hf hb.2
  refine ⟨_, ⟨hcb.push hi, (cochainComplex.supp_push_subset i _).trans range_i.subset⟩, ?_⟩
  rw [cochainComplex.d_push hi (hcb.closed i), cochainComplex.d_pull, hbd,
    cochainComplex.pull_push hf (hca.closed f), cochainComplex.push_pull hi hs]

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem high_normed
    (V : Opens E) :
    (spread E).VanishesAbove (Module.finrank ℝ E) V := by
  apply ((spread E).high_mvStable (graded E) _).cover
    {W | Convex ℝ (W : Set E)}
  · intro W hw n hn a ha hp hd
    rcases (supp a).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact ⟨0, Submodule.zero_mem _, by rw [map_zero, supp_eq_empty.mp h]⟩
    let o := Yamabe.Fredholm.LinearOrientation.pos E
    obtain ⟨q, b, hbc, hbs, hbd⟩ := (thom_unique o x W.isOpen hw (ha.2 hx) a ha.1 ha.2 hd).exists
    have htn : (cochainComplex E).p n (q • thom o x) = 0 := by
      rw [← ((is_thom o x).smul q).eq, (cochainComplex E).project_comp, ite_eq_right (ne_of_gt hn)]
    refine ⟨_, (graded E).p (n-1) ⟨hbc, hbs⟩, ?_⟩
    rw [← (cochainComplex E).pd, hbd, map_sub, hp.eq, htn, sub_zero]
  · exact fun _ hu _ hv => Convex.inter hu hv
  · intro x hx
    obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp V.isOpen x hx
    exact ⟨⟨Metric.ball x r, Metric.isOpen_ball⟩, convex_ball x r,
      Metric.mem_ball_self hr, hs⟩

end

public section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X] {d : ℤ}

/-- High-degree compact-support vanishing inside open subsets. -/
theorem LocalDimension.vanishesAbove (h : LocalDimension d X) (U : Opens X) :
    (spread X).VanishesAbove d U := by
  apply ((spread X).high_mvStable (graded X) _).cover
    {V | ∀ W ≤ V, (spread X).VanishesAbove d W}
    (fun V hv => hv V le_rfl)
    (fun _ hv _ _ _ hw => hv _ (hw.trans inf_le_left))
  intro x hx
  obtain ⟨E, _, _, _, rfl, g, V, hv, hxv, hg⟩ := h x
  refine ⟨U ⊓ ⟨V, hv⟩, ?_, ⟨hx, hxv⟩, inf_le_left⟩
  intro W hw
  have hwv : (W : Set X) ⊆ V := hw.trans inf_le_right
  have emb := hg.comp (.inclusion hwv (W.isOpen.preimage continuous_subtype_val))
  exact high_transfer high_normed W ⟨_, emb.continuous⟩ emb

/-- Global high-degree compact-support vanishing. -/
theorem LocalDimension.vanish (h : LocalDimension d X)
    (n : ℤ) (hn : d < n)
    (a : cochainComplex X) (ha : compactSupport a) (hp : (cochainComplex X).HasDegree n a) (hd : (cochainComplex X).d a = 0) :
    ∃ t : cochainComplex X, compactSupport t ∧ (cochainComplex X).d t = a := by
  obtain ⟨t, ht, htd⟩ := h.vanishesAbove ⊤ n hn (mem_spread_top.mpr ha) hp hd
  exact ⟨t, ht.1, htd⟩

end

end Yamabe.Cohomology.AlexanderSpanier

end OAI
