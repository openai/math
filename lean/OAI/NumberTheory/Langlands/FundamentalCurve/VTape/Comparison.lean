module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.QuotientCapacity
import OAI.NumberTheory.Langlands.Degree.CapacityRecovery
import OAI.NumberTheory.Langlands.Degree.OptCharges

/-!
# A projection comparison for null invariance

`Witness` compares old capacity data (cut U, inside a relaxed cut U₀)
to new data (V, V₀) shifted by n, with concentration error ε.
`transport` takes limits of such comparisons.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Arith Filter MeasureTheory Topology
open scoped Ac RankMetric

variable {R : Arith} [Ambient R] {A B : R.Bundle}

/-- Local intermediate experiment comparing two pairs of cuts. -/
def Witness (A B : R.Bundle) (U U₀ : A.Cut) (V V₀ : B.Cut) (n ε : ℝ) : Prop :=
  V ≤ V₀ ∧
  ∃ (C D H : R.Bundle) (i : Mor H.gen C.gen) (p : Mor C.gen (B.tensor D).gen),
    Bundle.SES H C (B.tensor D) i p ∧ C.Neutral ∧
    0 < D.rank ∧ (∫ t, |t - n| ∂D.slope) ≤ D.rank * ε ∧
    ∃ X X₀ Z : C.Cut, C.Clear Z ∧ X = X₀ ⊓ Z ∧
      p.push X ≤ (tRight _).sub V ∧ p.push X₀ ≤ (tRight _).sub V₀ ∧
      X₀ ⊓ p.ker = ⊥ ∧
      (∀ t, 0 ≤ t → C.degree.capacity X t = D.rank * A.degree.capacity U t) ∧
      (∀ t, 0 ≤ t → C.degree.capacity X₀ t = D.rank * A.degree.capacity U₀ t)

private lemma cap_le (hn : A.Neutral) (U : A.Cut) {t : ℝ} (ht : 0 ≤ t) :
    A.degree.capacity U t ≤ t * rk U := by
  apply A.degree.capacity_le_of_forall
  intro V hv d hd
  have : d ≤ 0 := by exact_mod_cast hd.trans (hn.nonpos V)
  linarith only [this, mul_le_mul_of_nonneg_left (rk_mono hv) ht]

lemma cap_clear_bound (hn : A.Neutral) (W : A.Cut) {Z : A.Cut} (hz : A.Clear Z)
    {t : ℝ} (ht : 0 ≤ t) :
    A.degree.capacity W t ≤ A.degree.capacity (W ⊓ Z) t + t * (rk W - rk (W ⊓ Z)) := by
  have hz' : (↑(0 : ℝ) : EReal) ≤ A.d Z := by rw [hz, EReal.coe_zero]
  linarith only [A.degree.le_capacity t le_rfl hz', cap_le hn (W ⊔ Z) ht,
    A.degree.capacity_supermod t W Z,
    congrArg (t * ·) (rk_sup_add_rk_inf W Z)]

private lemma rank_lb (hb : B.Neutral) {U : A.Cut} (hu : A.Rational U) {X : B.Cut}
    {r : ℝ} (hr : 0 < r)
    (h : ∀ t, 0 ≤ t → B.degree.capacity X t = r * A.degree.capacity U t) :
    r * rk U ≤ rk X := by
  by_contra! hc
  obtain ⟨t, ht⟩ := exists_gt (max 0 (- (r * hu.subbundle.deg) / (r * rk U - rk X)))
  rw [max_lt_iff, div_lt_iff₀ (sub_pos.mpr hc)] at ht
  linarith only [mul_le_mul_of_nonneg_left (A.degree.le_capacity t le_rfl
    hu.d_eq_subbundle.ge) hr.le, ht.2, h t ht.1.le, cap_le hb X ht.1.le]

private lemma cross_bound {C : R.Bundle} {i : Mor A.gen B.gen} {p : Mor B.gen C.gen}
    (h : Bundle.SES A B C i p) (hn : B.Neutral) {X X₀ Z : B.Cut} {Y Y₀ : C.Cut}
    (hz : B.Clear Z) (hx : X = X₀ ⊓ Z) (hy : Y ≤ Y₀)
    (hX : p.push X ≤ Y) (hX₀ : p.push X₀ ≤ Y₀) (hd : X₀ ⊓ p.ker = ⊥)
    {t v : ℝ} (ht : 0 ≤ t) (hv : t ≤ v) :
    C.degree.capacity Y t + B.degree.capacity X₀ v ≤
      B.degree.capacity X t + t * (rk Y - rk X) + C.degree.capacity Y₀ v := by
  let W := X₀ ⊓ p.pull Y
  have hW : W ⊓ Z = X := by
    rw [show W ⊓ Z = X₀ ⊓ Z ⊓ p.pull Y from inf_right_comm .., ← hx]
    exact inf_eq_left.mpr (Mor.push_le_iff.mp hX)
  have hd' : W ⊓ p.ker = ⊥ :=
    bot_unique ((inf_le_inf inf_le_left le_rfl).trans hd.le)
  have hr : rk W ≤ rk Y := by
    refine le_trans ?_ (rk_mono (show p.push W ≤ Y from Mor.push_le_iff.mpr inf_le_right))
    rw [Sb.rk_eq, Sb.rk_eq, ← Length.sb_push_add _ p W, hd', Length.sb_bot, add_zero]
  have hi := cap_clear_bound hn W hz ht
  rw [hW] at hi
  linarith only [hi, mul_le_mul_of_nonneg_left hr ht, capacity_cross h hv hd Y,
    C.degree.capacity_mono (sup_le hX₀ hy) v]

variable [ChargeTensorAPI] {U U₀ : A.Cut} {V V₀ : B.Cut} {n ε : ℝ}

private lemma concentration
    (h : (∫ t, |t - n| ∂B.slope) ≤ B.rank * ε) (U : A.Cut) (t : ℝ) :
    |(A.tensor B).degree.capacity ((tRight _).sub U) t -
      B.rank * A.degree.capacity U (t+n)| ≤ B.rank * ε * rk U := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (rk_nonneg _))
  have := (A.tensorLaw_left B).concentration U t n
  rw [Sb.rk_top] at this
  exact this

lemma Witness.forward (w : Witness A B U U₀ V V₀ n ε) {t : ℝ} (ht : 0 ≤ t) :
    A.degree.capacity U t ≤ B.degree.capacity V (t+n) + ε * rk V := by
  obtain ⟨_,_,_,_,_,p,h,_,hr,hε,X,X₀,Z,_,hx,hX,_,hd,c,_⟩ := w
  have hd' : X ⊓ p.ker = ⊥ := by
    rw [hx, inf_right_comm, hd, bot_inf_eq]
  have := capacity_exact h t X
  rw [hd', c _ ht, Degree.capacity_bot, zero_add] at this
  apply (mul_le_mul_iff_right₀ hr).mp
  refine this.trans ((Degree.capacity_mono _ hX t).trans ?_)
  linarith only [(abs_le.mp (concentration hε V t)).2]

lemma Witness.reverse (w : Witness A B U U₀ V V₀ n ε) (hu : A.Rational U)
    {t v : ℝ} (ht : 0 ≤ t) (hv : t ≤ v) :
    B.degree.capacity V (t+n) - A.degree.capacity U t ≤
      (B.degree.capacity V₀ (v+n) - A.degree.capacity U₀ v)
        + ε * (rk V + rk V₀) + t * (rk V - rk U) := by
  obtain ⟨hle,C,D,_,_,p,h,hn,hr,hε,X,X₀,Z,hz,hx,hX,hX₀,hd,c,c₀⟩ := w
  have := cross_bound h hn hz hx ((tRight _).sub_mono hle) hX hX₀ hd ht hv
  rw [c _ ht, c₀ _ (ht.trans hv), Sb.rk_tRight_sub] at this
  rw [show len _ D.gen = D.rank from rfl] at this
  apply (mul_le_mul_iff_right₀ hr).mp
  linarith only [this, mul_le_mul_of_nonneg_left (rank_lb hn hu hr c) ht,
    (abs_le.mp (concentration hε V t)).1, (abs_le.mp (concentration hε V₀ v)).2]

def Matched (A B : R.Bundle) (U : A.Cut) (V : B.Cut) (n : ℝ) : Prop :=
  rk U = rk V ∧
    ∃ d : ℝ, A.d U = d ∧ B.d V = ↑(d - n * rk V)

omit [ChargeTensorAPI] in
lemma Matched.tendsto (h : Matched A B U V n) :
    Tendsto (fun t => B.degree.capacity V (t+n) - A.degree.capacity U t)
      atTop (𝓝 0) := by
  obtain ⟨hr,d,hu,hv⟩ := h
  have h₁ := A.degree.tendsto_capacity_sub U
  have h₂ := B.degree.tendsto_capacity_sub V
  rw [show A.degree U = _ from hu, EReal.tendsto_coe] at h₁
  rw [show B.degree V = _ from hv, EReal.tendsto_coe] at h₂
  have := (((h₂.comp (tendsto_atTop_add_const_right _ n tendsto_id)).add_const (n * rk V)).sub h₁)
  rw [sub_add_cancel, sub_self] at this
  refine this.congr fun t => ?_
  simp only [Function.comp_apply, id_eq, hr]
  ring

lemma transport {S S₀ : ℕ → B.Cut} (hs : Tendsto S atTop (𝓝 V))
    (hs₀ : Tendsto S₀ atTop (𝓝 V₀)) (hle : ∀ j, V ≤ S j) (hle₀ : ∀ j, V₀ ≤ S₀ j)
    (hw : ∀ j, ∀ ε : ℝ, 0 < ε → Witness A B U U₀ (S j) (S₀ j) n ε)
    {t : ℝ} (ht : 0 ≤ t) :
    A.degree.capacity U t ≤ B.degree.capacity V (t+n) ∧
    (A.Rational U → rk U = rk V → Matched A B U₀ V₀ n →
      B.degree.capacity V (t+n) ≤ A.degree.capacity U t) := by
  have hlim := B.degree.tendsto_capacity hs (tendsto_const_nhds (x := t+n)) (.of_forall hle)
  have hr := (continuous_rk.tendsto _).comp hs
  have hr₀ := (continuous_rk.tendsto _).comp hs₀
  have e := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  constructor
  · have h := hlim.add (e.mul hr)
    rw [zero_mul, add_zero] at h
    exact ge_of_tendsto' h (fun j => (hw j _ (by positivity)).forward ht)
  · intro hu hrank hm
    rw [← sub_nonpos]
    refine ge_of_tendsto hm.tendsto ?_
    filter_upwards [eventually_ge_atTop t] with v hv
    have hc := B.degree.tendsto_capacity hs₀ (tendsto_const_nhds (x := v+n)) (.of_forall hle₀)
    have h := ((hc.sub_const (A.degree.capacity U₀ v)).add (e.mul (hr.add hr₀))).add
      ((hr.sub_const (rk U)).const_mul t)
    rw [show rk V - rk U = 0 by rw [hrank,sub_self], mul_zero, zero_mul, add_zero, add_zero] at h
    exact le_of_tendsto_of_tendsto' (hlim.sub_const _) h
      (fun j => (hw j _ (by positivity)).reverse hu ht hv)

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape
