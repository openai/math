module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Stub
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.Pay
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
public import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.RankedMoments
import Mathlib.MeasureTheory.Function.L2Space

/-! Stub at a threshold from an approximate bounded toll flag. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open _root_.MeasureTheory Set


lemma level_distance {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (F G : Score2 L) {r t u : ℝ} (hr : 0 < r) (h : |t-u| ≤ r) :
    rdist (F.ge t) (G.ge u) ≤
      F.law.real (Icc (t - 2*r) (t + 2*r)) + dist F G ^ 2 / r ^ 2 := by
  let J := F.pairGrid G
  have f : J.Realizes F Prod.fst := F.realizes_fst G
  have g : J.Realizes G Prod.snd := F.realizes_snd G
  let X := Prod.fst (β := ℝ) ⁻¹' Icc (t - 2*r) (t + 2*r)
  let Y := {p : ℝ × ℝ | r^2 ≤ (p.1 - p.2)^2}
  rw [← f.cut_ge, ← g.cut_ge]
  change rdist (J.cut (Prod.fst ⁻¹' Ici t)) (J.cut (Prod.snd ⁻¹' Ici u)) ≤ _
  rw [J.rdist_cut
      ((UpperEvent.Ici _).preimage f.meas f.mono) ((UpperEvent.Ici _).preimage g.meas g.mono)]
  apply le_trans (b := J.law.real (X ∪ Y))
  · refine measureReal_mono ?_
    intro p hp
    by_cases hy : p ∈ Y
    · exact Or.inr hy
    change ¬ r^2 ≤ (p.1 - p.2)^2 at hy
    have hy' := abs_lt_of_sq_lt_sq' (not_le.mp hy) hr.le
    rw [abs_le] at h
    left
    change (t ≤ p.1 ∧ ¬ u ≤ p.2) ∨ (u ≤ p.2 ∧ ¬ t ≤ p.1) at hp
    change t - 2*r ≤ p.1 ∧ p.1 ≤ t + 2*r
    rcases hp with hp|hp <;> constructor <;> linarith [hy'.1,hy'.2]

  apply (measureReal_union_le ..).trans (add_le_add _ _)
  · rw [f.law]
    simp [X, Measure.real, Measure.map_apply measurable_fst measurableSet_Icc]
  · rw [le_div_iff₀' (by positivity), Score2.dist_eq, Score.d2_sq_eq_integral,
      ← Score.law_pairGrid]
    apply mul_meas_ge_le_integral_of_nonneg
    · exact Filter.Eventually.of_forall fun _ => sq_nonneg _
    · exact ((f.memLp F.l2).sub (g.memLp G.l2)).integrable_sq

lemma fee_offer {S : Static} {X : Screen S} (p : Fee X) {A} (F : X.Flag A)
    {t r R B K : ℝ} (rpos : 0 < r) (kpos : 0 < K) (lo : -R ≤ t - r) (hi : t + r ≤ B)
    (bound : F.InRange (-R) B) (pay : p.toll R F ≤ ↑(r*K)) :
    ∃ u : ℝ, |t-u| ≤ r ∧ p.bill (F.ge u) ≤ K := by
  by_contra! h
  let I := Ioc (t-r) (t+r)
  have cost := (p.bill_integral_le_toll bound (s := I) measurableSet_Ioc
    (Ioc_subset_Ioc lo hi)).trans pay
  have low : eIntegral (volume.restrict I) (fun _ => (K : EReal)) ≤ ↑(r*K) := by
    apply (eIntegral_mono_ae _).trans cost
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with u hu
    exact (h u (abs_le.mpr ⟨by linarith [hu.2],by linarith [hu.1]⟩)).le
  unfold I at low
  rw [eIntegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
    EReal.coe_ennreal_ofReal, max_eq_left (by linarith), ← EReal.coe_mul, EReal.coe_le_coe_iff] at low
  linarith [mul_pos rpos kpos]

theorem Geo.stub_level (g : Geo) (b : Box) {A} (F G : (g.F.slot (g.box .low b)).Flag A)
    {t r R B ε C : ℝ} (rpos : 0 < r) (cpos : 0 < C) (lo : -R ≤ t - r) (hi : t + r ≤ B)
    (bound : G.InRange (-R) B)
    (pay : (g.F.fee _).toll R G ≤ ↑(r*(C*formatCost b)))
    (err : F.law.real (Icc (t - 2*r) (t + 2*r)) + dist F G ^ 2 / r ^ 2 ≤ ε) :
    g.Stub b (F.ge t) ε C := by
  obtain ⟨u,hu,hc⟩ := fee_offer _ _ rpos (mul_pos cpos (formatCost_pos b)) lo hi bound pay
  exact ⟨_,(level_distance F G rpos hu).trans err,hc⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
