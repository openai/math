module

public import OAI.NumberTheory.Langlands.DegreeTensorDefs
public import OAI.NumberTheory.Langlands.Score.ScoreDegreeDefs
public import OAI.NumberTheory.Langlands.IndepPair.ScoreTensor
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.Majorant
import OAI.NumberTheory.Langlands.PairInd
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rectangle formula implies lower bound on convolution

P1 (`amb:tilts`). A slight simplification: no finite meshes.
Predicted degree is the pairing with the external tensor HN.
By the rectangle rule it is exact on rectangles of HN levels.
It is a lower bound on degree on staircases of such rectangles,
by supermodularity. Thus on strict levels of external tensor HN,
by a limit.
-/

public section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.IndepPair

open Combinatorics.Langlands Probability.Langlands

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]
  (P : IndepPair L M N)
  {D : Degree L} {E : Degree M} {H : Degree N}
  {F : Score L} {G : Score M}

private theorem pair_rect_aux (hf : F.L1) (hg : G.L1)
    {α β : Type*}
    [PartialOrder α] [MeasurableSpace α] [StandardBorelSpace α] [UpperCodes α]
    [PartialOrder β] [MeasurableSpace β] [StandardBorelSpace β] [UpperCodes β]
    {A : Grid α L} {B : Grid β M} {s t x y}
    (rf : A.Realizes F x) (rg : B.Realizes G y)
    (hs : UpperEvent s) (ht : UpperEvent t) :
    (P.tensor F G).pair (.ind (P.rect (A.cut s) (B.cut t))) =
      F.pair (.ind (A.cut s)) * rk (B.cut t) + G.pair (.ind (B.cut t)) * rk (A.cut s) := by
  have ix : Integrable x (A.law.restrict s) := (rf.integrable hf).integrableOn
  have iy : Integrable y (B.law.restrict t) := (rg.integrable hg).integrableOn
  rw [← P.cut_tensorGrid_prod A B hs ht,
    (rf.tensor P rg).pair_ind (hs.prod ht), rf.pair_ind hs, rg.pair_ind ht,
    A.rk_cut hs, B.rk_cut ht, law_tensorGrid, ← Measure.prod_restrict,
    integral_add (ix.comp_fst _) (iy.comp_snd _), integral_fun_fst, integral_fun_snd]
  simp [measureReal_def, mul_comm]

theorem pair_rect (hf : F.L1) (hg : G.L1) (a : L) (b : M) :
    (P.tensor F G).pair (.ind (P.rect a b)) =
      F.pair (.ind a) * rk b + G.pair (.ind b) * rk a := by
  have ra := F.realizes_snd (.ind a)
  have rb := G.realizes_snd (.ind b)
  simpa [ra.cut_ge, rb.cut_ge, not_le.mpr (zero_lt_one (α := ℝ))] using
    P.pair_rect_aux hf hg (F.realizes_fst (.ind a)) (G.realizes_fst (.ind b))
      (ra.event_ge 1) (rb.event_ge 1)

theorem law_tensor_eq : (P.tensor F G).law = F.law ∗ G.law :=
  P.law_tensor F G

theorem rectRule_degree (hf : F.L1) (hg : G.L1) :
    P.RectRule F.degree G.degree (P.tensor F G).degree := by
  intro a b _ _
  have ht : (P.tensor F G).L1 :=
    (hf.mapScore P.leftHom).add (hg.mapScore P.rightHom)
  rw [Score.degree_apply ht, Score.degree_apply hf, Score.degree_apply hg, P.pair_rect hf hg,
    EReal.coe_add, EReal.coe_mul, EReal.coe_mul]

variable {P}

omit [CutOK N] in
theorem RectRule.add (h : P.RectRule D E H) {D' E' H'} (h' : P.RectRule D' E' H') :
    P.RectRule (D + D') (E + E') (H + H') := by
  intro a b ha hb
  rw [Degree.add_apply, EReal.add_ne_bot_iff] at ha hb
  simp only [Degree.add_apply]
  rw [h a b ha.1 hb.1, h' a b ha.2 hb.2,
    EReal.right_distrib_of_nonneg_of_ne_top
      (EReal.coe_nonneg.mpr (rk_nonneg b)) (EReal.coe_ne_top _),
    EReal.right_distrib_of_nonneg_of_ne_top
      (EReal.coe_nonneg.mpr (rk_nonneg a)) (EReal.coe_ne_top _)]
  exact add_add_add_comm ..

theorem RectRule.tilt (h : P.RectRule D E H) (hf : F.L1) (hg : G.L1) :
    P.RectRule (D + F.degree) (E + G.degree) (H + (P.tensor F G).degree) :=
  h.add (P.rectRule_degree hf hg)

omit [CutOK L] [CutOK M] [CutOK N] in
theorem RectRule.swap (h : P.RectRule D E H) : P.swap.RectRule E D H := by
  intro b a hb ha
  rw [swap_rect, h a b ha hb, add_comm]

section Staircase

variable {α : Type*} [Preorder α] [MeasurableSpace α] {f : α → ℝ} {S : Score N}

private theorem pair_mod {A : Grid α N} (rf : A.Realizes S f) (hS : S.L1)
    {s t : Set α} (hs : UpperEvent s) (ht : UpperEvent t) :
    S.pair (.ind (A.cut s ⊔ A.cut t)) + S.pair (.ind (A.cut s ⊓ A.cut t)) =
      S.pair (.ind (A.cut s)) + S.pair (.ind (A.cut t)) := by
  have hi := rf.integrable hS
  rw [← A.cut_union hs ht, ← A.cut_inter hs ht, rf.pair_ind (hs.union ht),
    rf.pair_ind (hs.inter ht), rf.pair_ind hs, rf.pair_ind ht,
    ← integral_indicator (hs.union ht).meas, ← integral_indicator (hs.inter ht).meas,
    ← integral_indicator hs.meas, ← integral_indicator ht.meas,
    ← integral_add (hi.indicator (hs.union ht).meas) (hi.indicator (hs.inter ht).meas),
    ← integral_add (hi.indicator hs.meas) (hi.indicator ht.meas)]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  by_cases hx : x ∈ s <;> by_cases hy : x ∈ t <;> simp [hx,hy, Set.indicator]

private def Good (H : Degree N) (A : Grid α N) (S : Score N) (x : N) : Prop :=
  ↑(S.pair (.ind x)) ≤ H x ∧ ∃ s, UpperEvent s ∧ A.cut s = x

private theorem good_bot {A : Grid α N} : Good H A S ⊥ :=
  ⟨by simp, ∅, .empty, A.cut_empty⟩

private theorem good_sup {A : Grid α N} (rf : A.Realizes S f) (hS : S.L1)
    {x y : N} (hx : Good H A S x) (hy : Good H A S y)
    (hi : H (x ⊓ y) ≤ ↑(S.pair (.ind (x ⊓ y)))) :
    Good H A S (x ⊔ y) := by
  obtain ⟨hx,s,hs,rfl⟩ := hx
  obtain ⟨hy,t,ht,rfl⟩ := hy
  refine ⟨?_, _, hs.union ht, A.cut_union hs ht⟩
  apply (EReal.addLECancellable_coe (S.pair (.ind (A.cut s ⊓ A.cut t)))).add_le_add_iff_right.mp
  rw [← EReal.coe_add, pair_mod rf hS hs ht, EReal.coe_add]
  exact (add_le_add hx hy).trans ((H.supermod ..).trans (add_le_add le_rfl hi))

open scoped RankMetric in
omit [CutOK L] [CutOK M] in
private theorem staircase {A : Grid α N} (rf : A.Realizes S f) (hS : S.L1)
    {x : ℝ → L} {y : ℝ → M} (hx : Monotone x) (hy : Antitone y)
    (hg : ∀ t, Good H A S (P.rect (x t) (y t)))
    (he : ∀ s t, H (P.rect (x s) (y t)) = ↑(S.pair (.ind (P.rect (x s) (y t))))) :
    let z := ⨆ t, P.rect (x t) (y t)
    ↑(S.pair (.ind z)) ≤ H z := by
  let r t := P.rect (x t) (y t)
  have fin (T : Finset ℝ) : Good H A S (T.sup r) := by
    induction T using Finset.induction_on_max with
    | empty => simpa using good_bot
    | insert t T h ih =>
      rw [Finset.sup_insert]
      refine good_sup rf hS (hg t) ih ?_
      rcases T.eq_empty_or_nonempty with hT | hT
      · simp [hT]
      let m := T.max' hT
      have hm : m ∈ T := T.max'_mem hT
      have hmt := (h m hm).le
      have lo : P.rect (x m) (y t) ≤ T.sup r :=
        (P.rect_mono le_rfl (hy hmt)).trans (Finset.le_sup (f := r) hm)
      have up : T.sup r ≤ P.rect (x m) ⊤ :=
        Finset.sup_le fun a ha => P.rect_mono (hx (T.le_max' a ha)) le_top
      have eq : r t ⊓ T.sup r = P.rect (x m) (y t) := by
        refine le_antisymm ?_ (le_inf (P.rect_mono (hx hmt) le_rfl) lo)
        refine (inf_le_inf le_rfl up).trans ?_
        unfold r
        rw [rect_inf_rect, inf_eq_right.mpr (hx hmt), inf_top_eq]
      rw [eq, he]
  intro z
  let := Ranked.metricSpace N
  have tend : Filter.Tendsto (fun u : Finset ℝ => u.sup r) Filter.atTop (nhds z) := by
    change Filter.Tendsto _ _ (nhds (⨆ t, r t))
    rw [iSup_eq_iSup_finset]
    simp_rw [← Finset.sup_eq_iSup]
    exact tendsto_atTop_iSup (fun _ _ => Finset.sup_mono)
  have tc := ((continuous_coe_real_ereal.comp
    (Score.uniformContinuous_pair_ind hS).continuous).tendsto z).comp tend
  by_contra! e
  obtain ⟨c,hc,hc'⟩ := exists_between e
  obtain ⟨T,h₁,h₂⟩ := ((tend.eventually (H.usc z c hc)).and
    (tc.eventually (lt_mem_nhds hc'))).exists
  exact h₁.not_ge (h₂.le.trans (fin T).1)

end Staircase

theorem RectRule.call_le_net (h : P.RectRule D E H) (t : ℝ) :
    ↑(callPayoff (D.hn.law ∗ E.hn.law) t) ≤ H.net t ((P.tensor D.hn E.hn).gt t) := by
  let S := P.tensor D.hn E.hn
  have hS : S.L1 := (D.hn_l1.mapScore _).add (E.hn_l1.mapScore _)
  have net : S.degree.net t (S.gt t) = callPayoff (D.hn.law ∗ E.hn.law) t := by
    have hh := S.degree.net_hn_gt t
    rwa [Degree.profit_eq_callPayoff, Score.hn_degree hS, P.law_tensor_eq] at hh
  rw [← net, Degree.net, Degree.net, Score.degree_apply hS]
  rw [sub_eq_add_neg, sub_eq_add_neg]
  refine add_le_add ?_ le_rfl
  change ↑(S.pair (.ind (S.gt t))) ≤ H (S.gt t)
  let x (u : ℝ) := D.hn.gt (t-u)
  let y (v : ℝ) := E.hn.ge v
  have he (u v) :
      H (P.rect (x u) (y v)) = ↑(S.pair (.ind (P.rect (x u) (y v)))) := by
    have hx := D.opt_hn_gt (t-u)
    have hy := E.opt_hn_ge v
    unfold x y S
    rw [h _ _ hx.ne_bot hy.ne_bot, hx.tight.eq_pair_hn, hy.tight.eq_pair_hn,
      P.pair_rect D.hn_l1 E.hn_l1, EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
  rw [show S.gt t = ⨆ u, P.rect (x u) (y u) from gt_tensor_left ..]
  refine staircase (D.hn.realizes.tensor P E.hn.realizes) hS
    (fun _ _ hu => D.hn.gt_antitone (sub_le_sub_left hu t)) E.hn.ge_antitone ?_ he
  intro u
  have hx := D.hn.realizes.event_gt (t-u)
  have hy := E.hn.realizes.event_ge u
  refine ⟨(he u u).ge, _, hx.prod hy, ?_⟩
  rw [cut_tensorGrid_prod _ _ _ hx hy, D.hn.realizes.cut_gt, E.hn.realizes.cut_ge]

theorem RectRule.call_le_profit (h : P.RectRule D E H) (t : ℝ) :
    callPayoff (D.hn.law ∗ E.hn.law) t ≤ H.profit t :=
  EReal.coe_le_coe_iff.mp ((h.call_le_net t).trans (H.net_le_profit t _))

theorem RectRule.hn (h : P.RectRule D E H) (hu : D.CallUpper E H) :
    H.hn = P.tensor D.hn E.hn := by
  symm
  refine Degree.eq_hn_of_gt fun t => le_antisymm (H.net_le_profit ..)
    ((EReal.coe_le_coe_iff.mpr (hu t)).trans (h.call_le_net t))

end OAI.NumberTheory.Langlands.IndepPair
