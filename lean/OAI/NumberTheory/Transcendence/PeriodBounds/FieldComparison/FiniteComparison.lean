module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.FinitePlaces
public import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.Inequality
import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.Geometry
import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.ExpectedCost
import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.EmbeddingLaws
import OAI.NumberTheory.Transcendence.Shared.PadicSpread

/-!
# The bridge

Use the product inequality on turned tensors; estimate the price columns;
amplify by translation-invariance. See `Shuttle`, which handles all the
combinatorics and all local costs.

This proves `Jump`, covering *Arithmetic estimates* Prop A.12 and *p-adic Schanuel* Lemma 7.1.
Also supplies `CentroidCosts`: retain only the archimedean prices, paying the full
margin for two rational places.

Modified: allow variable gaps throughout and possibly charge
the infinity-place tail in place of its thermal column (also as
needed for OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.JointArchimedeanPadicPrices, *p-adic Schanuel*; compare the earlier local weight estimates).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison

open ExactCosts Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Arith MeasureTheory Filter
attribute [local instance] Arith.primes_fact
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K] {B : ConicProfile K}
variable {t g : ℝ} (D : Portion B t) (S : Finset RPlace)
variable {X : Type} [Fintype X] [Nonempty X]

/-- RHS of the bridge inequality. -/
private def receipt (L : Layout Plane X) (x : X → K) : ℝ :=
  (∑ v ∈ S, (D.mean v L x - B.log L x)) +
    t * ∑' v, if v ∈ S then 0 else tailFee v x

private lemma receipt_hasSum (L : Layout Plane X) (x) :
    HasSum (fun v => if v ∈ S then D.mean v L x - B.log L x else t * tailFee v x)
      (receipt D S L x) := by
  have h : HasSum (fun v => if v ∈ S then D.mean v L x - B.log L x else 0)
      (∑ v ∈ S, (D.mean v L x - B.log L x)) := by
    convert hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s := S) (f := fun v =>
      if v ∈ S then D.mean v L x - B.log L x else 0) (fun _ hv => ite_eq_right hv) using 1
    exact Finset.sum_congr rfl fun _ hv => (ite_eq_left hv).symm
  refine (h.add ((summable_tailFee_off x S).hasSum.mul_left t)).congr_fun (fun v => ?_)
  by_cases hv : v ∈ S <;> simp [hv]

private lemma receipt_nonneg (pf : D.PF) (L : Layout Plane X) {x} (hx : x ≠ 0) :
    0 ≤ receipt D S L x := by
  obtain ⟨hs,h⟩ := pf L x hx
  refine h.trans (hasSum_le (fun v => ?_) hs.hasSum (receipt_hasSum D S L x))
  split
  · exact le_rfl
  · exact sub_le_iff_le_add'.mpr (D.mean_upper ..)

private lemma receipt_anti {S T : Finset RPlace} (h : S ⊆ T)
    (L : Layout Plane X) (x) :
    receipt D T L x ≤ receipt D S L x := by
  refine hasSum_le (fun v => ?_) (receipt_hasSum D T L x) (receipt_hasSum D S L x)
  split_ifs with t s s
  · exact le_rfl
  · exact sub_le_iff_le_add'.mpr (D.mean_upper ..)
  · exact (t (h s)).elim
  · exact le_rfl

private def rate (t g : ℝ) : ℝ :=
  t/2 * Real.log 2 - S.card * (2*g*Real.log 2) -
    g * Real.log (Real.cosh (t * Real.log 2 / g))

private def missing : ℝ := if none ∈ S then 0 else Real.log 2 / 2

private lemma sum_cost (hd : dyadic ∈ S) :
    ∑ v ∈ S, (cost t g v + g * Real.log 2) = - rate S t g - t * missing S := by
  by_cases ha : none ∈ S <;> simp [rate,cost,Finset.sum_add_distrib,ha,hd,missing] <;> ring

section
open Zap
open scoped Classical
variable {I : Type} [Fintype I]
variable {L L' : Layout Plane X} (C : Braid L L' I)

omit [Nonempty X] in
private lemma tail_out (v : RPlace) (hv : v ≠ none) (x : X → K) :
    tailFee v (out C x) = tailFee v x := by
  obtain _|p := v
  · contradiction
  unfold tailFee
  congr; ext σ
  rw [← eu_coldNorm, ← eu_coldNorm]
  let := coldNorm p σ
  congr 1
  apply le_antisymm
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_le (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_nonneg x) (fun z => (nu_out C x z).trans_le (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.norm_le_vectorSupNorm x _))
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_le (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_nonneg _) (fun z =>
      (nu_out C x (z,fun _ => false)).symm.trans_le (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.norm_le_vectorSupNorm (out C x) _))

private lemma tail_arch {x : X → K} (hx : x ≠ 0) :
    tailFee none (out C x) = tailFee none x + Fintype.card I * (Real.log 2 / 2) := by
  unfold tailFee
  rw [integral_sky, integral_sky]
  conv_lhs => enter [2, σ]; change Real.log (eu (σ ∘ out C x)); rw [post_log C hx]
  rw [Finset.expect_add_distrib, Finset.expect_const]
  · rfl
  · simp

private lemma mean_out {x} (hx : x ≠ 0) (v : RPlace) :
    D.mean v C.deck (out C x) - D.mean v L x ≤ ∑ i, cost t (C.gap i) v := by
  have up {Y : Type 1} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
      {f : Y → ℝ} {r : ℝ} (hf : Integrable f μ) (h : ∀ᵐ i ∂μ, f i ≤ r) : ∫ i, f i ∂μ ≤ r := by
    simpa using integral_mono_ae hf (integrable_const r) h
  obtain _|p := v <;>
    rw [Portion.mean,Portion.mean, ← Finset.expect_sub_distrib] <;>
    apply Finset.expect_le (by simp) <;>
    intro σ _
  · rw [← integral_sub (D.integrable_log ..) (D.integrable_log ..)]
    apply up
    · exact (D.integrable_log ..).sub (D.integrable_log ..)
    · exact (D.ae_support σ).mono fun P hp => sub_le_iff_le_add.mpr
        (Zap.arch C B hx σ P ((D.kind σ).perks _ hp))
  · let := coldNorm p σ
    rw [← integral_sub (SpreadDescent.integrable_log ..) (SpreadDescent.integrable_log ..)]
    apply up
    · exact (SpreadDescent.integrable_log ..).sub (SpreadDescent.integrable_log ..)
    · refine .of_forall fun P => sub_le_iff_le_add.mpr
        (Zap.finite C P _ (by simp) ?_ hx)
      intro he
      have hp : p.val = 2 := congrArg Subtype.val (Option.some.inj he)
      change ‖σ 2‖ = _
      rw [map_ofNat, show (2:ℂ_[p.val]) = p.val by exact_mod_cast hp.symm]
      -- As Arith.Local.Basic
      rw [← map_natCast (algebraMap ℚ_[p.val] ℂ_[p.val]), norm_algebraMap', Padic.norm_p,hp]
      norm_num

private lemma pay {x} (hx : x ≠ 0) (pf : D.PF) (hd : dyadic ∈ S) :
    ∑ i, rate S t (C.gap i) ≤
      receipt D S L x + S.card * (B.log L x - B.log L' x) := by
  have orig := receipt_nonneg D S pf C.deck (out_ne C hx)
  have tail : (∑' v, if v ∈ S then 0 else tailFee v (out C x)) =
      (∑' v, if v ∈ S then 0 else tailFee v x) + Fintype.card I * missing S := by
    rw [← sub_eq_iff_eq_add', ← (summable_tailFee_off (out C x) S).tsum_sub
      (summable_tailFee_off x S), tsum_eq_single none]
    · by_cases ha : none ∈ S <;> simp [ha,tail_arch C hx,missing]
    · intro v hv
      rw [tail_out C v hv, sub_self]
  have recov := recovery C B hx
  have col := Finset.sum_le_sum (s := S) fun v _ =>
    show D.mean v C.deck (out C x) - B.log C.deck (out C x) ≤
      (D.mean v L x - B.log L x) + (B.log L x - B.log L' x) +
      ∑ i, (cost t (C.gap i) v + C.gap i * Real.log 2) by
        rw [Finset.sum_add_distrib]
        linarith only [mean_out D C hx v, recov]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_comm] at col
  simp_rw [sum_cost S hd] at col
  rw [Finset.sum_sub_distrib (s := (Finset.univ : Finset I)), Finset.sum_neg_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at col
  unfold receipt at orig ⊢
  rw [tail] at orig
  linarith only [orig,col]
end

private def loom (pf : D.PF) (hd : dyadic ∈ S) :
    Shuttle K (rate S t) where
  tally L N x := receipt D S L x + S.card * (B.log L x - B.log N x)
  pay := by
    classical
    intro X _ _ L N x hx I _ C
    exact pay D S C hx pf hd
  amplify := by
    intro X f n L N x hx Y _ _ z
    have h := (receipt_hasSum D S (GridMoves.spread z L) (tpi fun _ => x)).unique
      (((receipt_hasSum D S L x).mul_left (Fintype.card Y : ℝ)).congr_fun fun v => by
        by_cases hv : v ∈ S
        · simp [hv,GridMoves.spread,D.mean_tpi _ _ (fun _ => hx),D.mean_translate,
            B.log_tpi _ (fun _ => hx),B.log_translate,mul_sub]
        · simp [hv,tailFee_tpi _ (fun _ => hx)]
          ring)
    rw [h]
    simp [GridMoves.spread,B.log_tpi _ (fun _ => hx),B.log_translate]
    ring

private lemma extend_pay {L N : Layout Plane X} {x} (hx : x ≠ 0)
    (pf : D.PF) {d : ℕ} (hg : 0 < g) (hd : 0 < d) (h : Spread L N g d)
    (hb : dyadic ∈ S) :
    t/2 * Real.log d - S.card * B.margin L N x g d - loss t g d ≤ receipt D S L x := by
  have h₂ : Real.log d / Real.log 2 * Real.log 2 = Real.log d :=
    div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have paid : Real.log d / Real.log 2 * rate S t g -
      S.card * (B.log L x - B.log N x) ≤ receipt D S L x :=
    sub_le_iff_le_add.mpr ((loom D S pf hb).bound hx hd hg h)
  rw [← show t/2 * Real.log d - S.card * B.margin L N x g d - loss t g d =
      Real.log d / Real.log 2 * rate S t g - S.card * (B.log L x - B.log N x) by
        unfold ConicProfile.margin loss rate
        linear_combination (2*g*S.card-t/2)*h₂] at paid
  exact paid

private lemma quad {d : ℕ} (hg : 0 < g) (hd : 0 < d) :
    loss t g d ≤ Real.log 2 / (2*g) * t^2 * Real.log d := by
  have hd' := Real.log_nonneg (by exact_mod_cast hd : (1:ℝ) ≤ d)
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h := Real.log_le_log (Real.cosh_pos _) (Real.cosh_le_exp_half_sq (t*Real.log 2/g))
  rw [Real.log_exp] at h
  unfold loss
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ g * (Real.log d / Real.log 2))).trans_eq ?_
  field_simp

/-- The bridge inequality, for any retained columns including infinity and dyadic. -/
public theorem jump : Jump := by
  intro K _ _ B t D _ht pf X _ _ L N x hx g d hg hd h
  have bound := fun S (_ : none ∈ S) => extend_pay D S hx pf hg hd h
  refine ⟨?_, quad hg hd, bound⟩
  -- Arbitrarily many retained columns would pay arbitrarily much if negative!
  by_contra! hn
  let S : Finset RPlace := {none, dyadic}
  obtain ⟨n, hn'⟩ := exists_nat_gt
    ((receipt D S L x + loss t g d - t/2 * Real.log d) / (-B.margin L N x g d))
  obtain ⟨T,hT,hc⟩ := Infinite.exists_superset_card_eq S (max n S.card) (le_max_right ..)
  have hn'' : (n : ℝ) ≤ T.card := by exact_mod_cast (hc.symm ▸ le_max_left n S.card : n ≤ T.card)
  have hh := (div_lt_iff₀ (neg_pos.mpr hn)).mp (hn'.trans_le hn'')
  have lo := (bound T (hT (by simp [S])) (hT (by simp [S]))).trans (receipt_anti D hT L x)
  linarith only [hh,lo]

/-- Quadratic corollary useful when not observing the dyadic column. -/
public theorem bridge (ht : 0 < t) (pf : D.PF)
    {L N : Layout Plane X} {x} (hx : x ≠ 0)
    {d : ℕ} (hg : 0 < g) (hd : 0 < d) (h : Spread L N g d)
    (ha : none ∈ S)
    (b : RPlace → ℝ) (hb : Summable b)
    (hfee : ∀ v, (if v ∈ S then 0 else tailFee v x) ≤ b v) :
    t/2 * Real.log d - (insert dyadic S).card * B.margin L N x g d -
        Real.log 2 / (2*g) * t^2 * Real.log d ≤
      (∑ v ∈ S, (D.mean v L x - B.log L x)) + t * ∑' v, b v := by
  obtain ⟨_,q,pay⟩ := jump B D ht pf L N x hx g d hg hd h
  refine (sub_le_sub le_rfl q).trans
    ((pay (insert dyadic S) (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self ..)).trans ?_)
  refine (receipt_anti D (Finset.subset_insert _ _) L x).trans ?_
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ((summable_tailFee_off x S).tsum_le_tsum hfee hb) ht.le)

public theorem CentroidCosts.of_prerequisites : CentroidCosts := by
  constructor
  intro K _ _ P t ht X _ _ L N x hx g d hg hd h S hS ha b hb hf
  let D := P.portion t ht
  have l := OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.bridge D S ht (P.pf t ht) hx hg hd h ha b hb hf
  rw [← Finset.sum_attach] at l
  refine l.trans (add_le_add (Finset.sum_le_sum ?_) le_rfl)
  rintro ⟨v,hv⟩ -
  obtain rfl : v = none := hS hv
  exact sub_le_sub (D.mean_none _ _).le le_rfl

private lemma rate_two (hg : 0 < g) (hc : S.card = 2) :
    reward 1 g ≤ rate S 1 g := by
  have h := quad (t := 1) hg (by decide : 0 < 2)
  unfold reward rate
  rw [hc]
  unfold loss at h
  rw [Nat.cast_ofNat, div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'] at h
  rw [Nat.cast_ofNat]
  linear_combination h

/-- Pay on one actual price column, allowing the archimedean
norm if retaining a finite place instead (for *p-adic Schanuel*). -/
public lemma gift (d : Portion B 1) (pf : d.PF)
    {L N : Layout Plane X} {f : ℝ} (hm : Move 1 L N f)
    {x} (hx : x ≠ 0) (ix : ∀ i, IsIntegral ℤ (x i)) (v : RPlace) :
    2 * B.log N x - B.log L x + f ≤
      d.mean v L x + if v = none then 0 else tailFee none x := by
  obtain ⟨s, hv, hc⟩ := Infinite.exists_superset_card_eq ({v, dyadic} : Finset RPlace) 2
    (by exact (Finset.card_insert_le _ _).trans (by simp))
  have h : f ≤ receipt d s L x + s.card * (B.log L x - B.log N x) := by
    obtain ⟨I, _, a, b, c, l, r, reads, exit_rel, rew⟩ := hm
    refine rew.trans ((Finset.sum_le_sum ?_).trans
      ((loom d s pf (hv (by simp))).weave hx a b c l r reads exit_rel))
    exact fun i _ => rate_two _ (norm_pos_iff.mpr (reads i).1) hc
  have h₁ := h.trans (add_le_add (receipt_anti d
    (Finset.singleton_subset_iff.mpr (hv (Finset.mem_insert_self ..))) L x) le_rfl)
  rw [hc, Nat.cast_ofNat, receipt, Finset.sum_singleton, one_mul,
    (summable_tailFee_off _ _).tsum_eq_add_tsum_ite none] at h₁
  simp only [show (none ∈ ({v} : Finset RPlace)) = (v = none) by simp [eq_comm]] at h₁
  have tail : (∑' w, if w = none then 0 else
      if w ∈ ({v} : Finset RPlace) then 0 else tailFee w x) ≤ 0 := by
    -- Adapted from TensorArrays/CalorimeterProof one_dim
    refine tsum_nonpos ?_
    rintro (_|p)
    · simp
    rw [ite_eq_right (by simp)]
    split
    · exact le_rfl
    refine integral_nonpos fun σ => ?_
    rw [size_norm (by simp)]
    let := Ring.toIntAlgebra (completedAt (some p))
    exact Real.log_nonpos (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
        norm_le_one_of_integral ((ix i).map σ.toIntAlgHom))
  linarith only [h₁, tail]

end OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison
