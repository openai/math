module

public import Mathlib.Topology.Algebra.Group.Basic
public import OAI.NumberTheory.Langlands.WireSys.RightAct.ActClosed
import OAI.MeasureTheory.Langlands.HaarProb
import OAI.NumberTheory.Langlands.RankPP.RankComplete
import OAI.NumberTheory.Langlands.Supermodular.Penalty
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Approximating by invariant cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}

/-- A nonnegative continuous submodular loss has a minimizer, chosen
invariant under all loss-preserving self-embeddings. -/
theorem exists_minimizer [S.Complete] (f : S.pred X → ℝ)
    (hc : Continuous f) (hp : ∀ x, 0 ≤ f x)
    (h : ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y) :
    ∃ x, (∀ y, f x ≤ f y) ∧
      ∀ e : S.Emb S, (∀ y, f (e y) = f y) → e x = x := by
  let g := fun x => ((- f x : ℝ) : EReal)
  have hg : Supermodular g := by
    intro x y
    simp only [g, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [h x y]
  obtain ⟨x, hx, hm⟩ := (hg.opt (continuous_coe_real_ereal.comp hc.neg).upperSemicontinuous
    ⟨0, fun y => EReal.coe_le_coe_iff.mpr (neg_nonpos.mpr (hp _))⟩).1
  change g x = _ at hx
  refine ⟨x, fun y => neg_le_neg_iff.mp (EReal.coe_le_coe_iff.mp
    ((le_iSup g y).trans hx.ge)), fun e he => ?_⟩
  have t : g (e x) = g x := by simp only [g, he]
  exact eq_of_le_of_rk_ge (hm (t.trans hx)) (e.rk_app x).ge

theorem submod_dist (x y z : S.pred X) :
    dist x (y ⊔ z) + dist x (y ⊓ z) ≤ dist x y + dist x z := by
  simpa only [sup_idem, inf_idem] using dist_sup_add_dist_inf x x y z

/-- A nearest cut in a complete subsystem, fixed by any symmetry that fixes the input
and preserves the subsystem. -/
theorem Sub.exists_nearest (U : S.Sub) [U.sys.Complete] (x : S.pred X) :
    ∃ y : S.pred X, U.mem y ∧
      (∀ z, U.mem z → dist x y ≤ dist x z) ∧
      ∀ e : S.Emb S, e x = x → U ≤ e.comap U → e y = y := by
  let f := fun y => dist x (U.incl y)
  obtain ⟨y, h, h'⟩ := exists_minimizer f
    (continuous_const.dist U.incl.isometry.continuous) (fun _ => dist_nonneg)
    (fun _ _ => submod_dist ..)
  refine ⟨U.incl y, U.incl_mem y, fun z hz => h ⟨z, hz⟩, fun e hx he => ?_⟩
  let e' := U.lift (e.comp U.incl) (fun y => he (U.incl_mem y))
  suffices e' y = y from congrArg (fun z => U.incl z) this
  refine h' e' (fun z => ?_)
  change dist x (e (U.incl z)) = dist x (U.incl z)
  conv_lhs => rw [← hx, e.dist_app]

namespace RightAct

open MeasureTheory.Langlands

open _root_.MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {a : S.RightAct G} [S.Complete]

/-- Averaging approximation. No factor loss in the diameter bound. -/
theorem IsContinuous.exists_fixed [CompactSpace G] (ha : a.IsContinuous) {x : S.pred X} {d : ℝ}
    (hd : ∀ g, dist (a.act g x) x ≤ d) :
    ∃ y, (∀ g, a.act g y = y) ∧ dist x y ≤ d := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let f := fun y => ∫ g, dist (a.act g x) y ∂haarProb G
  have hi (y) : Integrable (fun g => dist (a.act g x) y) (haarProb G) :=
    ((ha x).dist continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc : LipschitzWith 1 f := by
    have h (y z) : f y - f z ≤ dist y z := by
      unfold f
      rw [← integral_sub (hi y) (hi z)]
      have q : (∫ _g, dist y z ∂haarProb G) = dist y z := by simp
      rw [← q]
      exact integral_mono ((hi _).sub (hi _)) (integrable_const _) fun g =>
        (sub_le_iff_le_add'.mpr (dist_triangle _ z y)).trans_eq (dist_comm ..)
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    simpa only [Real.dist_eq, abs_sub_le_iff, NNReal.coe_one, one_mul] using
      And.intro (h y z) ((h z y).trans_eq (dist_comm ..))
  have hs (y z) : f (y ⊔ z) + f (y ⊓ z) ≤ f y + f z := by
    unfold f
    rw [← integral_add (hi _) (hi _), ← integral_add (hi _) (hi _)]
    exact integral_mono ((hi _).add (hi _)) ((hi _).add (hi _)) fun _ => submod_dist ..
  obtain ⟨y, h, t⟩ := exists_minimizer f hc.continuous
    (fun _ => integral_nonneg fun _ => dist_nonneg) hs
  have fix (g) : a.act g y = y := by
    refine t _ (fun z => ?_)
    unfold f
    rw [← integral_mul_right_eq_self _ g]
    simp only [act_mul_app, Emb.dist_app]
  refine ⟨y, fix, ?_⟩
  calc
    _ = f y := by
      unfold f
      have hj (g : G) : dist (a.act g x) y = dist x y := by
        conv_lhs => rw [← fix g, Emb.dist_app]
      simp [hj]
    _ ≤ f x := h x
    _ ≤ d := by simpa using integral_mono (hi x) (integrable_const d) hd

/-- Averaging over a compact subgroup. -/
theorem IsContinuous.exists_fixed_subgroup (ha : a.IsContinuous)
    (H : Subgroup G) (hH : IsCompact (H : Set G)) {x : S.pred X} {d : ℝ}
    (hd : ∀ g ∈ H, dist (a.act g x) x ≤ d) :
    ∃ y, (a.fix H).mem y ∧ dist x y ≤ d := by
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH
  obtain ⟨y, h, d⟩ := (ha.comp (f := H.subtype) continuous_subtype_val).exists_fixed
    (x := x) (fun g => hd g g.property)
  exact ⟨y, fun g hg => h ⟨g, hg⟩, d⟩

open Filter Topology

theorem IsContinuous.exists_approx_fix (ha : a.IsContinuous)
    {ι : Type*} (H : ι → Subgroup G) (hc : ∀ i, IsCompact (H i : Set G))
    (hb : ∀ U ∈ 𝓝 (1 : G), ∃ i, (H i : Set G) ⊆ U)
    (x : S.pred X) {ε : ℝ} (he : 0 < ε) :
    ∃ i y, (a.fix (H i)).mem y ∧ dist x y < ε := by
  obtain ⟨i, h⟩ := hb {g | dist (a.act g x) x < ε/2} ((ha x).continuousAt (x := 1)
    (by rw [act_one_app]; exact Metric.ball_mem_nhds _ (half_pos he)))
  obtain ⟨y, t, d⟩ := ha.exists_fixed_subgroup _ (hc i) (x := x) (d := ε/2)
    (fun _ hg => le_of_lt (h hg))
  exact ⟨i, y, t, d.trans_lt (half_lt_self he)⟩

end RightAct
end OAI.NumberTheory.Langlands.WireSys
