module

public import OAI.NumberTheory.Langlands.AR.Maps
public import OAI.NumberTheory.Langlands.Mor.Canopy
public import OAI.NumberTheory.Langlands.Score.ScoreDegreeDefs
public import OAI.NumberTheory.Langlands.Degree.HNDefs
public import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Price
import OAI.NumberTheory.Langlands.Degree.NeutralHN
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Majorant
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Indicated tests for leakage

* Optimizer lifts exactly as canopy.
* Coarse leakage estimate against a disjoint mark, using a proxy.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.AR.Flat
open Filter Degree

variable {I : Type} {n : I → ℝ} {R : AR n} {x y : R.C}
    {p : Mor x y} {f : Score (Sb (R.gen y))}
    {a N : ℝ}

lemma hn_canopy (h : R.Flat) (hp : (R.gen.map p).Epic) (hle : a ≤ N) (hf : f.InRange a N) :
    (R.degree x + ((R.gen.map p).canopy N f).degree).hn =
    (R.gen.map p).canopy N (R.degree y + f.degree).hn := by
  let P := R.gen.map p
  let D := R.degree x + (P.canopy N f).degree
  let E := R.degree y + f.degree
  change D.hn = P.canopy N E.hn
  have hc := P.canopy_range hf.1 hle
  symm
  refine IsHN.eq fun t => ?_
  by_cases ht : t ≤ N
  swap
  · have hd : (R.degree x).Neutral := ⟨h.d_nonpos _, h.d_top _⟩
    have hh : D.hn ≤ .constant N := (hd.tilt_range hc).2
    have hz : D.hn.ge t = ⊥ := le_bot_iff.mp (by simpa [ht] using hh t)
    simpa [Mor.ge_canopy, ht, hz] using D.net_hn_ge t
  rw [Mor.ge_canopy_of_le _ _ ht]
  apply (D.isOpt_iff_forall_le _ _).mpr
  let g (v) := f.pair (.ind v) - t * rk v
  have he (v) : E.net t v = R.d y v + ↑(g v) := by
    rw [net, Degree.add_apply, Score.degree_apply hf.bounded.l2.l1, sub_eq_add_neg, add_assoc,
      ← EReal.coe_neg, ← EReal.coe_add]
    rfl
  have hd (u) : D.net t u = (R.d x u + ↑(g (P.push u))) + ↑((N-t)*rk (u ⊓ P.ker)) := by
    have hr : rk (P.push u) + rk (u ⊓ P.ker) = rk u := (len _).sb_push_add ..
    rw [net, Degree.add_apply, Score.degree_apply hc.bounded.l2.l1,
      Mor.pair_ind_canopy _ hf.2 hf.bounded.l2.l1, sub_eq_add_neg, add_assoc, add_assoc,
      ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add, ← hr]
    congr 1
    apply congrArg
    unfold g
    ring
  intro u
  rw [hd, hd, hp.push_pull, inf_eq_right.mpr (P.ker_le_pull _), h.d_pull hp]
  apply add_le_add
  · refine (add_le_add (h.d_le_push p u) le_rfl).trans ?_
    rw [← he, ← he, E.net_hn_ge]
    exact E.net_le_profit ..
  · exact EReal.coe_le_coe (mul_le_mul_of_nonneg_left (rk_mono inf_le_right) (sub_nonneg.mpr ht))

lemma eventually_hn_canopy (h : R.Flat) (hp : (R.gen.map p).Epic) (hf : f.Bounded) :
    ∀ᶠ N in atTop, (R.degree x + ((R.gen.map p).canopy N f).degree).hn =
      (R.gen.map p).canopy N (R.degree y + f.degree).hn := by
  obtain ⟨a,b,ha,hb⟩ := hf
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop b] with N ha' hb'
  exact h.hn_canopy hp ha' ⟨ha, hb.trans (Score.constant_mono hb')⟩

end OAI.NumberTheory.Langlands.AR.Flat

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
open Fold

variable {I : Type} {n : I → ℝ} (R : AR n) {x : R.C}

noncomputable def scorch (k : ℝ) (F : Sb (R.gen x)) :=
  (R.degree x + ((Score.ind F).scale k).degree).hn

variable {R} {k : ℝ} {F Y : Sb (R.gen x)}

lemma test_range (hk : 0 ≤ k) : ((Score.ind F).scale k).InRange 0 k := by
  simpa using (Score.inRange_ind F).scale hk

private lemma test_degree (hk : 0 ≤ k) (u) :
    (R.degree x + ((Score.ind F).scale k).degree) u = R.d x u + ↑(k * rk (u ⊓ F)) := by
  rw [Degree.add_apply, Score.degree_apply (test_range hk).bounded.l2.l1,
    Score.scale_pair _ _ hk, Score.ind_pair_ind, inf_comm]
  rfl

lemma scorch_optim (hk : 0 ≤ k) : Optim R k F (scorch R k F) := by
  let D := R.degree x + ((Score.ind F).scale k).degree
  intro t u
  have h (v) : gain R k F t v = D.net t v := by
    rw [Degree.net, test_degree hk, sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add]
    rfl
  rw [h, h, scorch, D.net_hn_ge]
  exact D.net_le_profit ..

private lemma neutral (hf : R.Flat) (x) : (R.degree x).Neutral := ⟨hf.d_nonpos x, hf.d_top x⟩

lemma scorch_range (hf : R.Flat) (hk : 0 ≤ k) : (scorch R k F).InRange 0 k :=
  (neutral hf x).tilt_range (test_range hk)

/-- Coarse leakage bound into a disjoint region by price of an approximate proxy. -/
lemma scorch_leak (hf : R.Flat) (hk : 0 ≤ k) (hy : Y ⊓ F = ⊥)
    {b δ : ℝ} {u} (hb : -R.d x u ≤ ↑b) (hu : (len _).sbDist u F ≤ δ) :
    (scorch R k F).pair (.ind Y) ≤ b + k * δ := by
  let P := scorch R k F
  have hr : P.InRange 0 k := scorch_range hf hk
  have hl := hr.bounded.l2.l1
  have hr' : P.degree.hn.InRange 0 k := by rwa [Score.hn_degree hl]
  have hm : P.degree.total = k * rk F := by
    rw [Score.degree_total hl]
    unfold P
    rw [scorch, (neutral hf x).tilt_mean (test_range hk).bounded.l2.l1,
      Score.mean_scale _ hk, Score.mean_ind]
  have h1 := (P.degree.constant_le_hn_iff _).mp hr'.1 (Y ⊔ u)
  have h2 := (P.degree.hn_le_constant_iff _).mp hr'.2 (Y ⊓ u)
  simp only [hm, zero_mul, sub_zero, Score.degree_apply hl, EReal.coe_le_coe_iff] at h1 h2
  have h3 := (Score.supermodular_pair_ind hl Y u).trans (add_le_add h1 h2)
  have h4 : -b + k * rk (u ⊓ F) ≤ P.pair (.ind u) := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_neg]
    refine (add_le_add (EReal.neg_le.mp hb) le_rfl).trans ?_
    rw [← test_degree hk]
    exact Degree.le_pair_hn _ _
  have h5 := gap_mono_left (inf_le_right (a := Y) (b := u)) F
  rw [gap, inf_right_comm, hy, bot_inf_eq, rk_bot, sub_zero] at h5
  rw [← Sb.dist_eq, dist_eq_rdist, rdist, show gap F u = rk F - rk (F ⊓ u) from rfl,
    inf_comm F] at hu
  have h6 := mul_le_mul_of_nonneg_left
    ((add_le_add h5 le_rfl).trans hu) hk
  change P.pair _ ≤ _
  dsimp only at h3
  linarith only [h3,h4,h6]

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
