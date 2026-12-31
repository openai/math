module

public import OAI.NumberTheory.Langlands.UFrame.ScoreUI
public import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.ScoreLift
import OAI.NumberTheory.Langlands.RankLimit.ScoreWeakRep
import OAI.NumberTheory.Langlands.RankLimit.ScoreRepOps
import OAI.NumberTheory.Langlands.RankLimit.ScoreRepClosed
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.UltraLimit.UltraComplete

/-!
# L² score limits: tightness and lift

* Strong representatives are tight, converse to `ScoreTightLimit`.
* Every L² score has a strong representative (for surjective rank limit).
-/

public section

open Filter Topology
open scoped NNReal

namespace OAI.NumberTheory.Langlands.RankLimit

variable {I : Type*} {U : UFrame I} {L : I → Type*} {c : I → ℝ} {M : Type*}
  [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  [CompleteLattice M] [Ranked M] [CutOK M]
  {R : RankLimit U L c M}
  {f : ∀ i, Score2 (L i)} {F : Score2 M}

lemma lift_rep_bounded (R : RankLimit U L c M) (hr : Function.Surjective R)
    {F : Score2 M} {a b : ℝ} (hab : a ≤ b) (hF : F.InRange a b) :
    ∃ f, R.Rep f F ∧ ∀ i, (f i).InRange a b := by
  obtain ⟨f, hf, hb⟩ := R.lift_bounded hr hab hF
  let g (i) : Score2 (L i) := ⟨f i, Score.Bounded.l2 ⟨_, _, hb i⟩⟩
  refine ⟨g, HasScore.rep_bounded hf ⟨_, _, .of_forall hb⟩, hb⟩

lemma lift_rep_tendsto {H : ℕ → Score2 M} (h : Tendsto H atTop (𝓝 F))
    (hl : ∀ n, ∃ f, R.Rep f (H n)) : ∃ f, R.Rep f F := by
  let s (i) : ℝ≥0 := ⟨_, Real.sqrt_nonneg (c i)⟩
  choose g hg using hl
  have ub (n) : UltraBound U.ultra s (fun _ => 0) (g n) :=
    .of_tendsto ((hg n).tendsto_dist R.rep_zero)
  let x (n) := UltraLimit.mk (g n) (ub n)
  have xr (n) : UltraLimit.Represents (g n) (x n) := UltraLimit.represents_mk _ _
  have xd (n m) : dist (x n) (x m) = dist (H n) (H m) :=
    tendsto_nhds_unique ((xr n).tendsto_dist (xr m)) ((hg n).tendsto_dist (hg m))
  have cx : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    simp_rw [xd]
    exact Metric.cauchySeq_iff.mp h.cauchySeq
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete cx
  refine ⟨z.rep, rep_of_approx fun ε hε => ?_⟩
  obtain ⟨n, hn, hn'⟩ :=
    ((Metric.tendsto_nhds.mp h ε hε).and (Metric.tendsto_nhds.mp hz ε hε)).exists
  rw [dist_comm] at hn hn'
  exact ⟨_, _, hg n, hn, (z.represents_rep.tendsto_dist (xr n)).eventually (gt_mem_nhds hn')⟩

/-- Every limit L² score has strong representatives. -/
lemma lift_rep (R : RankLimit U L c M) (hr : Function.Surjective R) (F : Score2 M) :
    ∃ f, R.Rep f F := by
  have h : Tendsto (fun n : ℕ => F.clip (-n) n) atTop (𝓝 F) :=
    F.tendsto_clip_symm.comp tendsto_natCast_atTop_atTop
  refine lift_rep_tendsto h fun n => ?_
  have hn : -(n : ℝ) ≤ n := neg_le_self (by positivity)
  obtain ⟨f,hf,-⟩ := R.lift_rep_bounded hr (F := F.clip (-n) n) hn
    (F.toScore.inRange_clip hn)
  exact ⟨f,hf⟩

lemma Rep.clip (hf : R.Rep f F) (a b : ℝ) :
    R.Rep (fun i => (f i).clip a b) (F.clip a b) :=
  (hf.inf (R.rep_constant tendsto_const_nhds)).sup (R.rep_constant tendsto_const_nhds)

lemma Rep.sTight (hf : R.Rep f F) : U.STight c f := by
  intro ε hε
  have hd := Metric.tendsto_nhds.mp F.tendsto_clip_symm ε hε
  obtain ⟨a, ha, hd⟩ := ((eventually_ge_atTop 0).and hd).exists
  rw [dist_comm] at hd
  refine ⟨a, ?_⟩
  filter_upwards [(hf.tendsto_dist (hf.clip (-a) a)).eventually (gt_mem_nhds hd)] with i hi
  exact ⟨(f i).clip (-a) a, (f i).toScore.inRange_clip (neg_le_self ha), hi⟩

end OAI.NumberTheory.Langlands.RankLimit
