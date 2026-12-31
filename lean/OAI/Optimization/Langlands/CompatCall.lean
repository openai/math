module

public import OAI.Optimization.Langlands.CompatCallAPI
import OAI.NumberTheory.Langlands.Surrogate
import OAI.NumberTheory.Langlands.Degree.CompatBounds
import OAI.NumberTheory.Langlands.FlagReadout
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.NumberTheory.Langlands.Lovasz
import OAI.NumberTheory.Langlands.ERealIntegral
import Mathlib.Tactic.FinCases

/-! # Compatibility preserves interval profits on regular endpoints

Pin both endpoints. The HN filtration for D with pins has E-regular
cuts a.e. by compatibility; so profit is unaffected by restriction.
Remove pins via the surrogate formula.
-/

noncomputable section

namespace OAI.Optimization.Langlands

open NumberTheory.Langlands

open Filter _root_.MeasureTheory
open scoped NNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (D E : Degree L) {c : ℝ} {a b : L}

omit [CutOK L] in
private theorem ae_levels (F : Score L) (h : E.lovasz F ≠ ⊥) :
    ∀ᵐ t, E.rawP (F.ge t) := by
  have l : LowerIntegrable (E.layer F) := by
    refine ⟨(E.measurable_layer F).aemeasurable, lt_top_iff_ne_top.mpr fun eq => h ?_⟩
    rw [Degree.lovasz,eIntegral,eq]
    simp
  filter_upwards [l.ae_ne_bot] with t ht
  intro eq
  apply ht
  rw [Degree.layer,eq]
  simp

private theorem endpoint_score (h : a ≤ b) (ha : E.rawP a) (hb : E.rawP b) (N : ℝ≥0) :
    ∃ F : Score2 L, E.lovasz F ≠ ⊥ ∧ ∀ x, F.degree x =
      CutTilt.bonus [(N,a),(N,b)] x := by
  let C : FlagChain L 3 := {
    cut := ![⊥,a,b,⊤]
    mono := by
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      fin_cases i
      · exact bot_le
      · exact h
      · exact le_top
    cut_zero := rfl
    cut_last := rfl }
  have good : ∀ k, E.rawP (C.cut k) := by
    intro k
    fin_cases k
    · exact E.bot_ne_bot
    · exact ha
    · exact hb
    · exact E.top_ne_bot
  let s : Fin 3 → ℝ := ![2*N,N,0]
  have hs : Antitone s := by
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    fin_cases i
    · change (N:ℝ) ≤ 2*N
      linarith [N.coe_nonneg]
    · exact N.coe_nonneg
  refine ⟨C.point s, by rw [E.lovasz_point C good hs]; simp, fun x => ?_⟩
  rw [Score.degree_apply (C.point s).l2.l1,C.pair_point_ind hs,
    FlagChain.bonus,FlagChain.readout,Fin.sum_univ_three]
  simp only [CutTilt.bonus_cons,CutTilt.bonus_nil]
  change ((2*(N:ℝ) * (rk (x ⊓ a)-rk (x ⊓ ⊥)) + N*(rk (x ⊓ b)-rk (x ⊓ a)) + 0*_ : ℝ) : EReal) = _
  rw [inf_bot_eq,rk_bot]
  congr 1
  ring

variable (hd : D.hn.L2) (hc : D.Compat E c) (sub : ∀ x, E x ≠ ⊥ → D x ≠ ⊥)

include sub

omit [CutOK L] in
private theorem restrict_good : GoodRaw E.rawP D.rawD where
  bot := E.bot_ne_bot
  top := E.top_ne_bot
  zero := D.isRaw.zero
  bounded := D.isRaw.bounded.imp fun _ h x hx => h x (sub x hx)
  sup := E.goodRaw.sup
  inf := E.goodRaw.inf
  supermod h k := D.goodRaw.supermod (sub _ h) (sub _ k)

include hd hc

private theorem profits (h : a ≤ b) (ha : E.rawP a) (hb : E.rawP b) (N : ℝ≥0) :
    let d := D.rawD + CutTilt.bonus [(N,a),(N,b)]
    rawProfit E.rawP d = rawProfit D.rawP d := by
  intro d
  obtain ⟨F,hf,g⟩ := endpoint_score E h ha hb N
  let T := D + F.degree
  have val (x) (hx : D.rawP x) : T x = d x := by
    simp only [T,d,Degree.add_apply,g,Pi.add_apply,EReal.coe_add,D.coe_rawD hx]
  have hv : E.lovasz (D.prox F) ≠ ⊥ := ne_bot_of_le_ne_bot (by simp [hf]) (hc F)
  rw [Degree.prox, Degree.hn2_eq _ (D.tilt_l2 hd F)] at hv
  have e : IsRaw E.rawP d := (restrict_good D E sub).toIsRaw.tilt _
  have g : IsRaw D.rawP d := D.isRaw.tilt _
  apply (Continuous.ae_eq_iff_eq volume e.continuous_profit g.continuous_profit).mp
  filter_upwards [ae_levels E T.hn hv] with t ht
  refine le_antisymm (e.profit_le fun x hx => g.net_le (sub x hx) t) ?_
  refine g.profit_le fun x hx => le_trans ?_ (e.net_le ht t)
  rw [← EReal.coe_le_coe_iff,EReal.coe_sub,EReal.coe_sub,← val x hx,← val _ (sub _ ht)]
  exact (T.net_le_profit t x).trans_eq (T.net_hn_ge t).symm

public theorem compat_cell_profit (h : a ≤ b) (ha : E a ≠ ⊥) (hb : E b ≠ ⊥) :
    cellProfit (fun x => E x ≠ ⊥) (fun x => (D x).toReal) h =
    cellProfit (fun x => D x ≠ ⊥) (fun x => (D x).toReal) h := by
  funext t
  have ed (x) (hx : D.rawP x) := (D.coe_rawD hx).symm
  have he := (restrict_good D E sub).surrogate_limit D (fun x hx => ed x (sub x hx)) h ha hb t
  have hg := D.goodRaw.surrogate_limit D ed h (sub a ha) (sub b hb) t
  refine tendsto_nhds_unique he (hg.congr fun N => ?_)
  rw [surrogate,surrogate,profits D E hd hc sub h ha hb N]

end OAI.Optimization.Langlands
