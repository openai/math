module

public import OAI.NumberTheory.Langlands.AR.Maps
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Cloud
public import OAI.NumberTheory.Langlands.Mor.Canopy
public import OAI.NumberTheory.Langlands.PairSupport
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Leakage trial across horizontal quotients

Use an increasing family of root charge flags with a high plateau on the
quotient kernel, and the generic trial inequality from compression.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

namespace Penalty
open MeasureTheory

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  {f : Score L} {s : ℝ}

/-- One-level lower bound for the output penalty. -/
public theorem lower (hf : f.L1) (h : 0 ≤ f) (u : L) :
    s * gap (f.ge s) u ≤ f.mean - f.pair (.ind u) := by
  let g := f.slice (show u ≤ ⊤ from le_top)
  have h0 : f.ge 0 = ⊤ := top_unique (by simpa [Score.zero_def] using h 0)
  have μ : ∀ᵐ x ∂g.law, x ∈ Set.Ici (0:ℝ) := by
    rw [ae_iff]
    change g.law (Set.Ici _)ᶜ = 0
    rw [← measureReal_eq_zero_iff, measureReal_compl measurableSet_Ici]
    simp [g,h0,RankIcc.rk_eq,RankIcc.cut]
  have e : g.law.real (Set.Ici s) = gap (f.ge s) u := by
    rw [Score.law_real_Ici, Score.ge_slice, RankIcc.rk_cut, inf_top_eq, gap]
  rw [← e, mul_comm, ← smul_eq_mul, ← setIntegral_const, ← Score.pair_ind_top,
    ← Score.mean_slice hf le_top, ← integral_indicator measurableSet_Ici]
  refine integral_mono_ae ((integrable_const _).indicator measurableSet_Ici) (hf.slice le_top) ?_
  filter_upwards [μ] with x hx
  by_cases h : x ∈ Set.Ici s
  · rw [Set.indicator_of_mem h]; exact h
  · rw [Set.indicator_of_notMem h]; exact hx

lemma split {v w : L} {s t : ℝ}
    (hf : f.L1) (h : 0 ≤ f) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hv : v ≤ f.ge (2*s)) (hw : w ≤ f.ge (2*t)) (u : L) :
    s * gap v u + t * gap w u ≤ f.mean - f.pair (.ind u) := by
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (gap_mono_left hv u) hs)
    (mul_le_mul_of_nonneg_left (gap_mono_left hw u) ht)).trans ?_
  linarith [lower (s := 2*s) hf h u, lower (s := 2*t) hf h u]

end Penalty

variable {I : Type} {n : I → ℝ} {R S : AR n}
  {x y : R.C} {x' y' : S.C} {q : Mor x' y'}
  {C : Compress (R.degree x) (S.degree x')}

private lemma budget_move {a b x y : ℝ} {d e : EReal}
    (h : ↑a - d ≤ ↑x) (hm : d ≤ e)
    (h' : b ≤ a + (y-x)) : ↑b - e ≤ ↑y := by
  apply (EReal.sub_le_sub (EReal.coe_le_coe h') hm).trans
  rw [EReal.coe_add]
  change ↑a + ↑(y-x) + (-d) ≤ _
  rw [add_right_comm]
  exact (add_le_add h le_rfl).trans (by rw [← EReal.coe_add, add_sub_cancel])

private lemma lifted
    {f : Score (Sb (R.gen x))} (hf : f.Bounded) (hf0 : 0 ≤ f)
    (hflat : S.Flat)
    (J : Sb (S.gen y')) {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t)
    (hj : J ≤ (S.gen.map q).push ((C.S f).ge (2*k))) :
    ∃ u : Sb (S.gen y'), ↑(t * rk u + k * gap J u) - S.d _ u ≤
      ↑((C.S (R.degree x + f.degree).hn ⊓ .constant t).mean
        - t * rk (S.gen.map q).ker + t * gap (S.gen.map q).ker ((C.S f).ge (2*t))) := by
  obtain ⟨a,b,_,hb⟩ := hf
  have hr : f.InRange 0 b := ⟨hf0,hb⟩
  obtain ⟨u,hu⟩ := C.trial hr.bounded t
  have z := C.inRange hr
  have he := Penalty.split z.bounded.l2.l1 z.1 hk ht le_rfl le_rfl u
  have e₁ := mul_le_mul_of_nonneg_left
    ((gap_mono_left hj _).trans ((S.gen.map q).gap_push _ u)) hk
  have e₂ := mul_le_mul_of_nonneg_left
    (gap_triangle (S.gen.map q).ker ((C.S f).ge (2*t)) u) ht
  have e₃ : rk ((S.gen.map q).push u) + rk (u ⊓ (S.gen.map q).ker) = rk u :=
    (len _).sb_push_add _ _
  refine ⟨_, budget_move hu (hflat.d_le_push q u) ?_⟩
  rw [gap, inf_comm] at e₂
  linarith only [e₁,e₂,he, congrArg (t * ·) e₃]

open Filter Topology

/-- Horizontal trial. The hypothesis about slope filtrations of extended
charges is used for large plateaux only.

* `htest` recognizes enough of the charge support to fund leakage from `J`.
* `hhead` recognizes kernel.
* `hv` is leakage-test recognition away from kernel.
-/
public theorem horizontal_trial
    {p : Mor x y} (hp : (R.gen.map p).Epic)
    (hflat : S.Flat)
    (hkern : rk (R.gen.map p).ker = rk (S.gen.map q).ker)
    {f P : Score (Sb (R.gen y))}
    (hf : 0 ≤ f)
    (hP : P.Bounded)
    (hhn : ∀ᶠ N in atTop,
      (R.degree x + ((R.gen.map p).canopy N f).degree).hn = (R.gen.map p).canopy N P)
    (hhead : ∃ a, C.Rec a ∧ a.gt 0 ≤ (R.gen.map p).ker ∧
      (S.gen.map q).ker ≤ (C.S a).gt 0)
    {k : ℝ} (hk : 0 ≤ k)
    {J : Sb (S.gen y')}
    (htest : ∃ a, C.Rec a ∧ (∀ s, (R.gen.map p).push (a.ge s) ≤ f.ge s) ∧
      J ≤ (S.gen.map q).push ((C.S a).ge (2*k)))
    {v} (hv : C.Rec v)
    (hd : v.gt 0 ⊓ (R.gen.map p).ker = ⊥)
    {t B : ℝ} (ht : 0 ≤ t)
    (hb : P.pair (.ind ((R.gen.map p).push (v.gt 0))) +
      (rk (⊤ : Sb (R.gen y)) - rk (v.gt 0)) * t < B) :
    ∃ u : Sb (S.gen y'), ↑(t * rk u + k * gap J u) - S.d _ u ≤ ↑B := by
  obtain ⟨a,ha,hproj,hpay⟩ := htest
  obtain ⟨_,u,_,hu⟩ := C.rec_bounded ha
  obtain ⟨l,w,hPl,hPw⟩ := hP
  obtain ⟨c,hc,hcp,hcq⟩ := hhead
  have hfades := (fades_cloud (C:=C) hf (2*t)).mono
    (hcq.trans (le_cloud_of_head hc hcp hf _))
  have hm := Tendsto.const_mul t hfades
  rw [mul_zero] at hm
  obtain ⟨N,hN,hN₁,hN₂,hN₃,hhn,hg⟩ :=
    ((eventually_ge_atTop (0:ℝ)).and ((eventually_ge_atTop u).and ((eventually_ge_atTop l).and
      ((eventually_ge_atTop w).and (hhn.and
        (tendsto_order.mp hm |>.2 _ (sub_pos.mpr hb))))))).exists
  have hflag := (R.gen.map p).canopy_range hf hN
  have hsig := C.mono_rec ha hflag.bounded
    ((R.gen.map p).le_canopy (hu.trans (Score.constant_mono hN₁)) hproj)
  obtain ⟨U,hU⟩ := lifted hflag.bounded hflag.1 hflat J hk ht
    (hpay.trans ((S.gen.map q).push_mono (hsig (2*k))))
  refine ⟨U,hU.trans (EReal.coe_le_coe ?_)⟩
  rw [hhn]
  have he := C.cap_support ((R.gen.map p).canopy_range hPl hN₂).bounded hv t
  rw [Mor.pair_ind_canopy _ (hPw.trans (Score.constant_mono hN₃))
      (Score.Bounded.l2 ⟨_,_,hPl,hPw⟩).l1, hd, rk_bot, mul_zero, add_zero] at he
  have e : rk (⊤ : Sb (R.gen y)) + rk (R.gen.map p).ker = rk (⊤ : Sb (R.gen x)) := by
    simpa [Sb.rk_eq,hp.range] using (len _).sb_push_add (R.gen.map p) ⊤
  rw [← e,hkern] at he
  linarith only [he,hg]

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
