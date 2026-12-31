module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.BranchAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.EdgeOps
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Preserve

/-!
# Along-branch transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology _root_.MeasureTheory
open scoped Pointwise ENNReal

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D] [AtPrime D]
variable {I : Type} {z : I → ℝ} {x y : I} {X : Edges D I} {B : ℝ → Edges D I}

variable {i j : I} {f : D → ℝ}

lemma Edges.Good.local_finite (h : X.Good z) (ne : i ≠ j) (u) :
    LocalOn univ (X.S i j u) := by
  simpa [finite_allowed] using h.local_edge ne u

lemma Edges.Good.cont_finite (h : X.Good z) (ne : i ≠ j) (hf : NTest univ f) :
    Continuous (X.score i j f) :=
  h.continuous_score ne (hf.finite_allowed ..)

lemma tracks {Y : Edges D I} (hx : X.Good z) (hy : Y.Good z) {u : X.space} {v : Y.space}
    (test : ∀ i j, i ≠ j → ¬ isPair x y i j → ∀ f, NTest univ f →
      X.score i j f u = Y.score i j f v) :
    Tracks x y X u Y v :=
  fun i j ne h => (hx.local_finite ne _).ext (hy.local_finite ne _) isOpen_univ
    (test i j ne h)

namespace Sweep

variable (S : Sweep z x y X B)
variable {r R : ℝ} (hr : 1 < r) (hR : r < R)

private def comp : Comparison X.space (B r).space (B R).space where
  left := X.mean
  mid := (B r).mean
  right := (B R).mean
  t := (r-1)/(R-1)
  obs := X.Obs (B r) (B R) (fun _ _ _ => NTest univ)
  mem := by
    have h := sub_pos.mpr (hr.trans hR)
    exact ⟨div_pos (sub_pos.mpr hr) h,
      (div_lt_one h).mpr (sub_lt_sub_right hR _)⟩
  ok := S.along _ _ hr hR

private lemma mark (ne : i ≠ j) (hf : NTest univ f) :
    (S.comp hr hR).Marked
      (Comparison.triple (X.score i j f) ((B r).score i j f) ((B R).score i j f)) :=
  (S.comp hr hR).marked (S.tie.cont_finite ne hf) ((S.good _ hr).cont_finite ne hf)
    ((S.good _ (hr.trans hR)).cont_finite ne hf) (fun s => Edges.Obs.score s i j f ne hf)

private lemma tight (ne : i ≠ j) (np : ¬ isPair x y i j) (hf : NTest univ f) :
    (S.comp hr hR).NoSpread
      (Comparison.triple (X.score i j f) ((B r).score i j f) ((B R).score i j f)) :=
  let p : Probe D z := ⟨_,_,_,ne,hf.finite_allowed ..⟩
  (S.comp hr hR).noSpread (fun _ => rfl) (S.probe r hr p np) (S.probe R (hr.trans hR) p np)

include S hr

lemma match_tie (u : X.space) : ∃ v, Tracks x y X u (B r) v := by
  obtain ⟨R,hR⟩ := exists_gt r
  obtain ⟨v,h⟩ := (S.comp hr hR).match_left u (X.mem_support u)
  refine ⟨v,tracks S.tie (S.good r hr) (fun i j ne np f hf => ?_)⟩
  have m := S.mark hr hR ne hf
  exact (h _ m.pos m.neg (S.tight hr hR ne np hf)).symm

variable {v : (B r).space}

private lemma plan_left (P : (S.comp hr hR).Plan v) (u : X.space) (hu : u ∈ P.L.support) :
    Tracks x y X u (B r) v :=
  tracks S.tie (S.good _ hr) fun _ _ ne np _ hf =>
    (P.keep (S.mark hr hR ne hf) (S.tight hr hR ne np hf)).1 u hu

private lemma plan_right (P : (S.comp hr hR).Plan v) (w : (B R).space) (hw : w ∈ P.R.support) :
    Tracks x y (B r) v (B R) w :=
  tracks (S.good _ hr) (S.good _ (hr.trans hR)) fun _ _ ne np _ hf =>
    ((P.keep (S.mark hr hR ne hf) (S.tight hr hR ne np hf)).2 w hw).symm

lemma track (v : (B r).space) : ∃ u, Tracks x y X u (B r) v := by
  obtain ⟨R,hR⟩ := exists_gt r
  obtain ⟨P⟩ := (S.comp hr hR).plan v ((B r).mem_support v)
  obtain ⟨u,hu⟩ := P.L.support_nonempty
  exact ⟨u,S.plan_left hr hR P u hu⟩

variable {u : X.space} (hv : Tracks x y X u (B r) v) (hp : Predicts x y X u)
include hv hp

include hR in
private lemma estimate (hf : NTest univ f) :
    ∃ w, Tracks x y X u (B R) w ∧ ∃ a, 0 ≤ a ∧ a ≤ (B R).score x y f w ∧
      (1 - (r-1)/(R-1)) * X.score x y f u + (r-1)/(R-1) * a = (B r).score x y f v := by
  obtain ⟨P⟩ := (S.comp hr hR).plan v ((B r).mem_support v)
  have c := (S.good _ (hr.trans hR)).cont_finite S.ne hf
  obtain ⟨w,hw,e⟩ := P.R.exists_support_ge c
  refine ⟨w,hv.trans (S.plan_right hr hR P w hw),_,
    P.R.nonneg c (fun _ => integral_nonneg hf.nonneg),e,?_⟩
  have eq : P.L.expect (X.score x y f) = X.score x y f u := by
    refine (P.L.congr_support (S.tie.cont_finite S.ne hf) continuous_const
      (fun s hs => ?_)).trans (P.L.expect_const _)
    unfold Edges.score
    rw [hp s (hv.trans (S.plan_left hr hR P s hs).symm)]
  rw [← eq]
  exact P.expect (S.mark hr hR S.ne hf)

omit S hr hv hp in
private lemma lim (r a b : ℝ) :
    Tendsto (fun R => (1 - (r-1)/(R-1)) * a + (r-1)/(R-1) * b) atTop (𝓝 a) := by
  have h : Tendsto (fun R => (r-1)/(R-1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
  simpa using ((h.const_sub 1).mul_const a).add (h.mul_const b)

lemma extra_le : X.S x y u ≤ (B r).S x y v := by
  refine (S.tie.local_finite S.ne _).le_of_test ((S.good _ hr).local_finite S.ne _).loc
    isOpen_univ (fun f hf => le_of_tendsto (lim r _ 0) ?_)
  filter_upwards [eventually_gt_atTop r] with R hR
  obtain ⟨w,_,a,ha,_,e⟩ := S.estimate hr hR hv hp hf
  exact le_trans (by
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (S.comp hr hR).mem.1.le)) e.le

lemma score_le (hf : NTest univ f) (M : ℝ)
    (hM : ∀ R, 1 < R → ∀ w, Tracks x y X u (B R) w → (B R).score x y f w ≤ M) :
    (B r).score x y f v ≤ X.score x y f u := by
  refine ge_of_tendsto (lim r _ M) ?_
  filter_upwards [eventually_gt_atTop r] with R hR
  obtain ⟨w,hw,a,_,ha,e⟩ := S.estimate hr hR hv hp hf
  rw [← e]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ha.trans (hM R (hr.trans hR) w hw))
    (S.comp hr hR).mem.1.le)

/-- If matched outcomes have bounded exceptional mass on compacta in
a region then there is no excess in that region. -/
lemma no_excess {U : Set D} (openU : IsOpen U)
    (bdd : ∀ K, IsCompact K → K ⊆ U → ∃ M : ℝ≥0∞, M < ⊤ ∧
      ∀ R, 1 < R → ∀ w, Tracks x y X u (B R) w → (B R).S x y w K ≤ M) :
    (X.S x y u).restrict U = ((B r).S x y v).restrict U := by
  refine le_antisymm (Measure.restrict_mono subset_rfl (S.extra_le hr hv hp)) ?_
  have h := openU.measurableSet
  have s := subset_univ U
  refine ((((S.good _ hr).local_finite S.ne v).loc.mono s).restrict h).le_of_test
    (((S.tie.local_finite S.ne u).loc.mono s).restrict h).loc openU (fun f hf => ?_)
  rw [hf.restrict,hf.restrict]
  obtain ⟨M,fin,b⟩ := bdd (tsupport f) hf.compact hf.support
  obtain ⟨C,c⟩ := hf.hasCompactSupport.exists_bound_of_continuous hf.continuous
  refine S.score_le hr hv hp (hf.mono s) (M.toReal * max C 0) (fun R hR w hw => ?_)
  have bw := b R hR w hw
  have ff : TestOn (tsupport f) f := {hf with support := subset_rfl}
  unfold Edges.score
  rw [← ff.restrict]
  have m := bw.trans_lt fin
  exact le_trans (le_trans (le_abs_self _) (norm_setIntegral_le_of_norm_le_const m
    (fun x _ => (c x).trans (le_max_left C 0))))
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono fin.ne bw) (le_max_right ..))

end Sweep

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
