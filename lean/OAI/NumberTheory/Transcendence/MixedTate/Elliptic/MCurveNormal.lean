module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveAffine
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral

/-!
# Normality and valuations of the affine algebra

An almost-integral element, a quotient a/b of two of our modular
functions, can have no poles on ℍ; we show its holomorphic extension
belongs to our algebra.

We also derive valuation estimates for a point of this algebra over a
valued field. In particular, if f grows strictly slower at each cusp
than a power of j, the same strict inequality holds for valuations at
any point where the value of j is >1. The bridge is a degree estimate
on characteristic polynomial coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups _root_.OAI.NumberTheory.Transcendence.MixedTate.Modular LaurentSeries
open Filter Topology
open scoped Manifold

variable {N : ℕ} {f g : ℍ → ℂ}

lemma holo_on (hf : MDiff f) : AnalyticOnNhd ℂ (f ∘ ofComplex) upperHalfPlaneSet :=
  (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticOnNhd isOpen_upperHalfPlaneSet

lemma holo_at (hf : MDiff f) (z : ℍ) : AnalyticAt ℂ (f ∘ ofComplex) (z : ℂ) :=
  holo_on hf _ z.im_pos

lemma holo_ext (hf : MDiff f) (hg : MDiff g) {x : ℂ} (hx : x ∈ upperHalfPlaneSet)
    (h : ∃ᶠ y in 𝓝[≠] x, f (ofComplex y) = g (ofComplex y)) : f = g := by
  funext z
  have e := (holo_on hf).eqOn_of_preconnected_of_frequently_eq (holo_on hg)
    (convex_halfSpace_im_gt 0).isPreconnected hx h (x := (z:ℂ)) z.im_pos
  simpa using e

lemma holo_nonzero (hf : MDiff f) (hne : f ≠ 0) {x : ℂ} (hx : x ∈ upperHalfPlaneSet) :
    ∀ᶠ y in 𝓝[≠] x, f (ofComplex y) ≠ 0 := by
  by_contra! h
  exact hne (holo_ext hf mdifferentiable_const hx h)

lemma holo_cancel {b : ℍ → ℂ} (hb : MDiff b) (hne : b ≠ 0)
    (hf : MDiff f) (hg : MDiff g) (e : b * f = b * g) : f = g := by
  let z : ℍ := default
  apply holo_ext hf hg (x := (z : ℂ)) z.im_pos
  exact ((holo_nonzero hb hne z.im_pos).mono
    (fun _ hw => mul_left_cancel₀ hw (congrFun e _))).frequently

private lemma no_pole {b t : WithTop ℤ} (hb : b ≠ ⊤)
    (h : ∀ n : ℕ, 0 ≤ b + n*t) : 0 ≤ t := by
  lift b to ℤ using hb
  induction t with
  | top => exact le_top
  | coe t =>
    rw [WithTop.coe_nonneg]
    have h' : 0 ≤ b + ((b.toNat + 1 : ℕ) : ℤ)*t := by exact_mod_cast h (b.toNat+1)
    by_contra! hn
    have := mul_le_mul_of_nonneg_left (show t ≤ -1 by omega)
      (Int.natCast_nonneg (b.toNat+1))
    rw [mul_neg_one] at this
    omega

/-- Suppose b (a/b)^n extends holomorphically for each n. Then a/b does too. -/
lemma holo_extend {a b : ℍ → ℂ} (ha : MDiff a) (hb : MDiff b) (hne : b ≠ 0)
    (h : ∀ n : ℕ, ∃ c : ℍ → ℂ, MDiff c ∧ b * a^n = b^n * c) :
    ∃ f : ℍ → ℂ, MDiff f ∧ b * f = a := by
  let t := (a ∘ ofComplex) / (b ∘ ofComplex)
  have ht : MeromorphicOn t upperHalfPlaneSet :=
    fun x hx => (holo_on ha x hx).meromorphicAt.div (holo_on hb x hx).meromorphicAt
  let v := toMeromorphicNFOn t upperHalfPlaneSet
  have hv (x) (hx : x ∈ upperHalfPlaneSet) : AnalyticAt ℂ v x := by
    rw [← (meromorphicNFOn_toMeromorphicNFOn t _ hx).meromorphicOrderAt_nonneg_iff_analyticAt,
      meromorphicOrderAt_congr (ht.toMeromorphicNFOn_eq_self_on_nhdsNE hx)]
    apply no_pole (b := meromorphicOrderAt (b ∘ ofComplex) x)
    · rw [Ne, meromorphicOrderAt_eq_top_iff, not_eventually]
      exact (holo_nonzero hb hne hx).frequently
    intro n
    obtain ⟨c, hc, he⟩ := h n
    have eq : (b ∘ ofComplex) * t^n =ᶠ[𝓝[≠] x] c ∘ ofComplex := by
      filter_upwards [holo_nonzero hb hne hx] with y hy
      change b (ofComplex y) * (a (ofComplex y) / b (ofComplex y))^n = _
      rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ hy)]
      rw [eq_comm, mul_comm]
      exact (congrFun he _).symm
    rw [← meromorphicOrderAt_pow (ht x hx),
      ← meromorphicOrderAt_mul (holo_on hb x hx).meromorphicAt ((ht x hx).pow _),
      meromorphicOrderAt_congr eq]
    exact (holo_on hc x hx).meromorphicOrderAt_nonneg
  let f (z : ℍ) := v z
  have hfc (z : ℍ) : (f ∘ ofComplex) =ᶠ[𝓝 (z:ℂ)] v :=
    (eventuallyEq_coe_comp_ofComplex z.im_pos).fun_comp v
  have hf : MDiff f := fun z => UpperHalfPlane.mdifferentiableAt_iff.mpr
    ((hv _ z.im_pos).congr (hfc z).symm).differentiableAt
  let z : ℍ := default
  refine ⟨f, hf, holo_ext (hb.mul hf) ha (x := (z : ℂ)) z.im_pos (Eventually.frequently ?_)⟩
  filter_upwards [(hfc z).filter_mono nhdsWithin_le_nhds |>.trans
    (ht.toMeromorphicNFOn_eq_self_on_nhdsNE z.im_pos), holo_nonzero hb hne z.im_pos]
    with y he hy
  change b (ofComplex y) * ((f ∘ ofComplex) y) = _
  rw [he]
  exact mul_div_cancel₀ _ hy

variable [NeZero N]

lemma Weak.eventually_ne {k : ℤ} (hf : Weak N k f) (hne : f ≠ 0) :
    ∀ᶠ z in atImInfty, f z ≠ 0 :=
  hf.has.eventually_ne (fun h => hne (hf.ext (Weak.zero (k := k))
    (h.trans HasExpansion.zero.eq.symm)))

lemma hasExpansion_quot {a b : ℍ → ℂ} (ha : Weak N 0 a) (hb : Weak N 0 b)
    (hne : b ≠ 0) (e : b * f = a) :
    HasExpansion N f (expansion N a / expansion N b) :=
  (ha.has.div hb.has).congr (by
    filter_upwards [hb.eventually_ne hne] with z hz
    rw [← e, Pi.div_apply, Pi.mul_apply, mul_div_cancel_left₀ _ hz])

lemma Rational.of_quot {a b : ℍ → ℂ} (ha : Rational N 0 a) (hb : Rational N 0 b)
    (hne : b ≠ 0) (hf : MDiff f) (e : b * f = a) : Rational N 0 f := by
  have es (γ : SL(2, ℤ)) :
      (b ∣[(0:ℤ)] γ) * (f ∣[(0:ℤ)] γ) = a ∣[(0:ℤ)] γ := by rw [← mul_slash_SL2, e]; rfl
  have inv γ (hγ : topRow N γ = mark N) : f ∣[(0:ℤ)] γ = f :=
    holo_cancel hb.weak.holo hne (hf.slash 0 γ) hf (by
      have := es γ; rwa [ha.fix γ hγ, hb.fix γ hγ, ← e] at this)
  refine ⟨⟨fun γ hγ => inv γ ?_, hf, fun γ => ?_⟩, inv, ?_⟩
  · rw [topRow, show red N γ = 1 from hγ]
    exact row_ext rfl rfl
  · apply (hasExpansion_quot (ha.weak.slash γ) (hb.weak.slash γ) _ (es γ)).expands
    intro h
    apply hne
    rw [← SlashAction.slash_one (G := SL(2, ℤ)) (0:ℤ) b, ← mul_inv_cancel γ,
      SlashAction.slash_mul, h, SlashAction.zero_slash]
  · rw [(hasExpansion_quot ha.weak hb.weak hne e).eq]
    exact ha.rat.div hb.rat

instance : IsIntegrallyClosed (Aff N) := by
  let K := FractionRing (Aff N)
  rw [isIntegrallyClosed_iff K]
  intro x hx
  obtain ⟨b, hb, h⟩ := hx.isAlmostIntegral
  have hne := nonZeroDivisors.ne_zero hb
  have hne' : b.val ≠ 0 := fun e => hne (Subtype.ext e)
  obtain ⟨a, ha⟩ := h 1
  rw [pow_one, Algebra.smul_def] at ha
  have powers (n : ℕ) :
      ∃ c : ℍ → ℂ, MDiff c ∧ b.val * a.val^n = b.val^n * c := by
    obtain ⟨c, hc⟩ := h n
    have e : b * a^n = b^n * c := by
      apply IsFractionRing.injective _ K
      rw [map_mul, map_pow, map_mul, map_pow, ha, hc, Algebra.smul_def, mul_pow]
      exact mul_left_comm ..
    exact ⟨_, (rational c).weak.holo, congrArg Subtype.val e⟩
  obtain ⟨f, hf, e⟩ := holo_extend (rational a).weak.holo (rational b).weak.holo hne' powers
  let F : Aff N := ⟨_, (rational a).of_quot (rational b) hne' hf e⟩
  refine ⟨F, ?_⟩
  rw [← show b * F = a from Subtype.ext e, map_mul] at ha
  exact mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective _ K)).mpr hne) ha

/-! ## Valued behavior -/

open Polynomial

lemma eventually_j_ne : ∀ᶠ z in atImInfty, j z ≠ 0 := by
  apply weakJ.eventually_ne
  obtain ⟨z, hz⟩ := surj_j 1
  intro e; rw [e, Pi.zero_apply] at hz; exact zero_ne_one hz

lemma degree_test (p : ℚ[X]) (m : ℕ)
    (h : Tendsto (fun z => aeval (j z) p / j z ^ m) atImInfty (𝓝 0)) :
    p = 0 ∨ p.natDegree < m := by
  apply or_iff_not_imp_right.mpr
  intro hdeg
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hdeg)
  have ht : Tendsto (fun z => (j z)⁻¹) atImInfty (𝓝 0) := by simpa using limit_j_inv 0
  have he : aeval (0 : ℂ) p.reverse = 0 := by
    apply tendsto_nhds_unique ((p.reverse.continuous_aeval.tendsto 0).comp ht)
    have h' := h.mul (ht.pow n)
    rw [zero_mul] at h'
    refine h'.congr' (eventually_j_ne.mono (fun z hz => ?_))
    dsimp only [Function.comp_apply]
    rw [inv_pow, ← div_eq_mul_inv, ← div_mul_eq_div_div, ← pow_add, ← hn]
    rw [div_eq_iff (pow_ne_zero _ hz)]
    let := invertibleOfNonzero hz
    rw [← invOf_eq_inv]
    exact (eval₂_reverse_mul_pow _ _ _).symm
  rw [aeval_def, eval₂_at_zero, coeff_zero_reverse, map_eq_zero, leadingCoeff_eq_zero] at he
  exact he

/-- A cusp decay condition relative to j. -/
def Below (k : ℕ) (f : Aff N) : Prop :=
  ∀ γ : SL(2, ℤ), Tendsto (fun z => f.val (γ • z) / j z ^ k) atImInfty (𝓝 0)

/-- Cusp decay bounds the degrees in the characteristic polynomial. -/
lemma Below.degrees [Weighted] {k : ℕ} {f : Aff N} (hf : Below k f)
    (i : ℕ) (hi : i < Fintype.card (Deck N)) :
    (orbit f).coeff i = 0 ∨
    ((orbit f).coeff i).natDegree < k * (Fintype.card (Deck N) - i) := by
  apply degree_test
  simp_rw [← coeff_atJ, atJ_complex, sub_eq_add_neg, ← map_neg,
    Finset.prod_X_add_C_coeff _ _ (show i ≤ (Finset.univ (α := Deck N)).card by simpa using hi.le),
    Finset.card_univ, Finset.sum_div, pow_mul]
  rw [← Finset.sum_const_zero (s := Finset.powersetCard (Fintype.card (Deck N) - i)
    (Finset.univ (α := Deck N)))]
  apply tendsto_finsetSum
  intro t ht
  have hcard := (Finset.mem_powersetCard.mp ht).2
  have hne : t.Nonempty := Finset.card_pos.mp (hcard.symm ▸ Nat.sub_pos_of_lt hi)
  simp_rw [← hcard, ← Finset.prod_const, ← Finset.prod_div_distrib, neg_div]
  rw [← zero_pow hne.card_pos.ne', ← Finset.prod_const]
  exact tendsto_finsetProd _ fun α _ => by simpa using (hf (rep α)).neg

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

private lemma root_bound {p : K[X]} (hp : p.Monic) {x : K} (hx : p.eval x = 0)
    (hpos : 0 < v x) :
    ∃ i < p.natDegree, v x ^ (p.natDegree - i) ≤ v (p.coeff i) := by
  by_contra! h
  have hv : v (p.eval x) = v x ^ p.natDegree := by
    rw [eval_eq_sum_range, v.map_sum_eq_of_lt (Finset.mem_range.mpr (Nat.lt_succ_self _))]
    · rw [hp.coeff_natDegree, one_mul, map_pow]
    · intro i hi
      have hi' : i < p.natDegree := by
        simpa [Nat.lt_succ_iff, ← lt_iff_le_and_ne] using hi
      rw [hp.coeff_natDegree, one_mul, map_mul, map_pow, map_pow]
      exact (mul_lt_mul_of_pos_right (h i hi') (pow_pos hpos i)).trans_eq
        (by rw [← pow_add, Nat.sub_add_cancel hi'.le])
  rw [hx, map_zero] at hv
  exact (pow_pos hpos _).ne hv

variable [CharZero K] [v.IsTrivialOn ℚ]

lemma val_aeval (p : ℚ[X]) (t : K) {b : Γ} (hb : 1 ≤ b) (ht : v t ≤ b) :
    v (aeval t p) ≤ b ^ p.natDegree := by
  rw [aeval_eq_sum_range]
  refine v.map_sum_le fun i hi => ?_
  by_cases h : p.coeff i = 0
  · rw [h, zero_smul, map_zero]; exact zero_le
  rw [Algebra.smul_def, map_mul, Valuation.IsTrivialOn.eq_one _ h, one_mul, map_pow]
  exact (pow_le_pow_left' ht i).trans (pow_le_pow_right' hb
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

variable [Weighted]

lemma val_bounded (χ : Aff N →ₐ[ℚ] K) (hj : v (χ (jAff N)) ≤ 1) (f : Aff N) :
    v (χ f) ≤ 1 := by
  by_contra! h
  obtain ⟨i, hi, hv⟩ := root_bound v (monic_atJ ..) (eval_atJ χ f) (one_pos.trans h)
  rw [coeff_atJ] at hv
  have hle := hv.trans (val_aeval v _ _ le_rfl hj)
  rw [one_pow] at hle
  exact (one_lt_pow₀ h (Nat.sub_pos_of_lt hi).ne').not_ge hle

lemma val_unit (χ : Aff N →ₐ[ℚ] K) (hj : v (χ (jAff N)) ≤ 1)
    {f : Aff N} (hf : IsUnit f) : v (χ f) = 1 := by
  obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.mp hf
  apply le_antisymm (val_bounded v χ hj f)
  calc
    1 = v (χ f) * v (χ g) := by rw [← map_mul, ← map_mul, hg, map_one, map_one]
    _ ≤ _ := mul_le_of_le_one_right' (val_bounded v χ hj g)

lemma Below.val_lt (χ : Aff N →ₐ[ℚ] K) (hj : 1 < v (χ (jAff N)))
    {k : ℕ} {f : Aff N} (hf : Below k f) :
    v (χ f) < v (χ (jAff N)) ^ k := by
  by_contra! h
  have hpos : 0 < v (χ f) := (pow_pos (one_pos.trans hj) _).trans_le h
  obtain ⟨i, hi, hv⟩ := root_bound v (monic_atJ ..) (eval_atJ χ f) hpos
  rw [natDegree_atJ] at hi hv
  rw [coeff_atJ] at hv
  rcases hf.degrees i hi with e | hlo
  · rw [e, map_zero, map_zero] at hv
    exact (pow_pos hpos _).not_ge hv
  · have hle := (pow_le_pow_left' h _).trans (hv.trans (val_aeval v _ _ hj.le le_rfl))
    rw [← pow_mul] at hle
    exact (pow_lt_pow_right₀ hj hlo).not_ge hle

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
