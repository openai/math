module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.AssignmentBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Dilation
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.ShearOrder
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Dial
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Metric
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Realify

/-!
# From small shear to central defect

Following *Arithmetic estimates*, latter part of L3c.
See related FullBand.Shear (especially scalar conjugation), etc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

open FullBand

variable [Digit] {Ω I J : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}

section

variable [Core] [StateSpace.DialLaw] [Finite I] [Finite J]

lemma dial_tensor (a : FullBand B t I) (b : FullBand B t J) (r : Ω → ℝ) :
    (a.tensor b).dial r = (a.dial r).tensor (b.dial r) :=
  ((a.shows.tensor b.shows).dial r).eq_of_eventuallyEq
    ((a.shows.dial r).tensor (b.shows.dial r))
    (.of_forall fun _ => StateSpace.dial_tensor ..)

lemma dial_reindex (a : FullBand B t I) (e : I ≃ J) (r : Ω → ℝ) :
    (a.reindex e).dial r = (a.dial r).reindex e :=
  ((a.shows.reindex e).dial r).eq_of_eventuallyEq ((a.shows.dial r).reindex e)
    (.of_forall fun _ => StateSpace.dial_reindex ..)

lemma dial_pile (a : J → FullBand B t I) (r : Ω → ℝ) :
    (pile a).dial r = pile (fun j => (a j).dial r) :=
  ((BandFamily.Shows.pile fun j => (a j).shows).dial r).eq_of_eventuallyEq
    (BandFamily.Shows.pile fun j => (a j).shows.dial r)
    (.of_forall fun _ => StateSpace.dial_pile ..)

lemma dial_toComplex (a : FullBand B t I) (r : Ω → ℝ) :
    a.toComplex.dial r = (a.dial r).toComplex := by
  rw [toComplex_eq, toComplex_eq, dial_reindex, dial_pile]

omit [StateSpace.DialLaw] in
lemma D_toComplex [StateSpace.TensorFacts] (a b : FullBand B t I) :
    a.toComplex.D b.toComplex = 2 * a.D b := by
  rw [toComplex_eq, toComplex_eq, D_reindex, D_pile]
  simp [two_mul]

end

section

variable [Numeric] [StateSpace.ActBlockLaw] [Fintype I] [DecidableEq I]

lemma D_glare (a b : FullBand B t I) (r : Ω → ℝ) :
    ((a.tensor b).act (fun i => blockLower I (Real.exp (-r i)))).D (a.tensor b)
      = (b.dial r).D a := by
  let T (i) := blockLower I (Real.exp (-r i))
  let S (_ : Ω) := blockLower I (-1 : ℝ)
  let d (i) := dialMatrix I (r i)
  let g (i) := fromBlocks (1 : Matrix I I ℝ) 0 0 (d i)
  have uT : ∀ᶠ i in B.U, IsUnit (T i) := .of_forall fun _ => isUnit_blockLower ..
  have uS : ∀ᶠ i in B.U, IsUnit (S i) := .of_forall fun _ => isUnit_blockLower ..
  have ud : ∀ᶠ i in B.U, IsUnit (d i) := .of_forall fun _ => by
    simp [d, dialMatrix_det_ne, isUnit_iff_isUnit_det]
  have ug : ∀ᶠ i in B.U, IsUnit (g i) := .of_forall fun _ => by
    simp [g, d, dialMatrix_det_ne, isUnit_iff_isUnit_det]
  have usg : ∀ᶠ i in B.U, IsUnit ((S * g) i) :=
    (uS.and ug).mono fun _ h => h.1.mul h.2
  have intertwine : S * g * T = g := by
    funext i
    simp [S, T, g, d, blockLower, dialMatrix_eq, fromBlocks_multiply, smul_smul, Real.exp_neg]
  have block : (a.tensor b).act g = a.tensor (b.dial r) :=
    (act_tensor (m := 1) (.of_forall fun _ => isUnit_one) ud a b).trans (by rw [act_one]; rfl)
  rw [← D_act usg, ← act_mul usg uT, intertwine, act_mul uS ug, block]
  exact D_blockLower ..

lemma sq_glare (a b : FullBand B t I) (r : Ω → ℝ) :
    ((a.tensor b).act (fun i => blockLower I (Real.exp (-r i)))).sq (a.tensor b)
      ≤ algebraMap ℝ _ t.width * (2 * (b.dial r).D a) := by
  let x := a.tensor b
  let T (i) := blockLower I (Real.exp (-r i))
  have sym : (x.act T).D x = x.D (x.act T) := by
    rw [← sub_eq_zero, D_sub, length_act]
    · simp [T,det_blockLower]
    · exact .of_forall fun _ => isUnit_blockLower ..
  rw [← D_glare]
  exact (sq_le (x.act T) x).trans_eq (by rw [← sym, two_mul])

end

section

variable [Numeric] [StateSpace.ActBlockLaw] [StateSpace.TensorFacts] [StateSpace.MaxwellConstruction] [StateSpace.DialLaw]

lemma jolt_le_hot {a : Activation B} {K : LogScale B.U} {b : Bond}
    (dia : a.Diamond K t b) {W : Square B t} (mark : a.Mark W)
    (s : ℝ) :
    B.eval (fun i => CuspComparison.jolt (a.red t i) (Real.exp (-(K.height i ^ s))) ^ 2) ≤
      algebraMap ℝ _ t.width * hot K W s := by
  let r (i) := K.height i ^ s
  have ht := sq_glare (B.M t) (a.R t) r
  have sh := (B.shows_m t).tensor dia.shows_r
  let T (i) := blockLower Unit (Real.exp (-r i))
  have uT : ∀ᶠ i in B.U, IsUnit (T i) := .of_forall fun _ => isUnit_blockLower ..
  rw [← (sh.act uT).sq sh, ← D_toComplex] at ht
  rw [hot, mark.marker_eq, mark.red_eq, Activation.RC, dial_toComplex]
  exact ht

lemma detect_covers {a : Activation B} {K : LogScale B.U} (wt : B.Trace K)
    {bond : Bond} (dia : a.Diamond K t bond)
    {W : Square B t} (mark : a.Mark W) (hw : 0 < t.width)
    {s b : ℝ} (le : s ≤ b) (hb : b < 1)
    (h : ∀ᶠ i in B.U, ∀ z : ℝ, 0 < z → z ≤ 1 →
      Real.log (1 / z) ≤ 1 * (K.height i) ^ b →
      t.width * √((1-b)/4) / 8 * √(Real.log (K.height i)) ≤ CuspComparison.jolt (a.red t i) z) :
    algebraMap ℝ _ (2 * t.width * etaFloor b) ≤ hot K W s := by
  have hw' : 0 < algebraMap ℝ (Ht B.U) t.width := by
    rw [← map_zero (algebraMap ℝ _)]
    exact algebraMap_strictMono _ hw
  apply (mul_le_mul_iff_right₀ hw').mp
  refine le_trans ?_ (jolt_le_hot dia mark s)
  let c := t.width * √((1-b)/4) / 8
  have : 0 < 1 - b := sub_pos.mpr hb
  have floor : etaFloor b ≤ (1-b)/600 := by
    rw [etaFloor, ite_eq_left hb]
    exact min_le_right ..
  have cheap : t.width * (2 * t.width * etaFloor b) ≤ c ^ 2 := by
    dsimp [c]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ t.width * (2 * t.width * ((1-b)/512)) := by
        gcongr
        exact floor.trans (by gcongr; norm_num)
      _ = _ := by ring
  rw [← map_mul]
  refine le_trans ((algebraMap_strictMono _).monotone cheap) ?_
  have f : B.eval (fun i => c ^ 2 * Real.log (K.height i)) = algebraMap ℝ _ (c ^ 2) :=
    B.eval_tendsto_iff.mpr <| tendsto_const_nhds.congr fun i => by
      rw [mul_left_comm, wt.weight_log, mul_one]
  rw [← f]
  apply B.eval_mono
  filter_upwards [h] with i hi
  rw [← Real.sq_sqrt (wt.log_pos i).le, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) (hi _ (Real.exp_pos _) ?_ ?_) _
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (wt.pos i).le _))
  · rw [one_div, Real.log_inv, Real.log_exp, neg_neg, one_mul]
    exact Real.rpow_le_rpow_of_exponent_le (wt.one_lt i).le le

end

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
