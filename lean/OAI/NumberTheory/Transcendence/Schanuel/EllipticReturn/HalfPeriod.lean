module
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Deck
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveTorsion
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveDisks
import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Domain

/-!
# Modular lambda and the three half periods

The ratio of differences of the three Weierstrass roots is a modular function
of level two. Its fibers are the orbits of the deck group. The expression for
the modular invariant in Legendre coordinates bounds the height at the cusp
and gives a covering of the complex plane punctured at zero and one.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

namespace HalfPeriod

open Filter Topology UpperHalfPlane CongruenceSubgroup
open MixedTate.Modular (red)
open MixedTate.Elliptic
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve hiding Deck
open scoped MatrixGroups Manifold ModularForm
open scoped Matrix

/-! ### Half periods -/

def halfTau : Row 2 := ![1, 0]
def halfOne : Row 2 := ![0, 1]
def halfSum : Row 2 := ![1, 1]

lemma halfTau_ne_zero : halfTau ≠ 0 := by decide
lemma halfOne_ne_zero : halfOne ≠ 0 := by decide
lemma halfSum_ne_zero : halfSum ≠ 0 := by decide

def root (v : Row 2) (τ : ℍ) := tatePeriod ^ 2 * torsion 2 v τ

lemma y_zero (v : Row 2) (τ : ℍ) : torsion 3 v τ = 0 := by
  rw [torsionY_zero]; ext; exact CharTwo.add_self_eq_zero _

variable {v w : Row 2}

lemma row_eq_of_root_eq (hv : v ≠ 0) (hw : w ≠ 0) {τ : ℍ}
    (h : root v τ = root w τ) : v = w :=
  torsion_ext hv hw (mul_left_cancel₀ (pow_ne_zero 2 tatePeriod_ne_zero) h)
    ((y_zero v τ).trans (y_zero w τ).symm)

lemma cubic_eq_zero (hv : v ≠ 0) (τ : ℍ) :
    4 * root v τ ^ 3 - (stdPair τ).g₂ * root v τ - (stdPair τ).g₃ = 0 := by
  have hx : root v τ = (stdPair τ).weierstrassP (arg v τ) :=
    mul_div_cancel₀ _ (pow_ne_zero 2 tatePeriod_ne_zero)
  have hy : (stdPair τ).derivWeierstrassP (arg v τ) = 0 := by
    rw [← zero_mul (tatePeriod ^ 3), ← div_eq_iff (pow_ne_zero 3 tatePeriod_ne_zero)]
    exact y_zero v τ
  rw [hx, ← (stdPair τ).derivWeierstrassP_sq _ (arg_not_mem hv τ), hy]
  simp

lemma mdifferentiable_root [Weighted] (hv : v ≠ 0) : MDiff (root v) :=
  mdifferentiable_const.mul (holo_torsion 2 hv)

lemma root_smul (g : SL(2, ℤ)) (v : Row 2) (τ : ℍ) :
    root v (g • τ) = root (v ᵥ* (red 2 g).val) τ * denom g τ ^ 2 := by
  unfold root
  rw [← slash_torsion (.inl rfl), ModularForm.SL_slash_apply, zpow_neg, zpow_natCast,
    ← mul_assoc, inv_mul_cancel_right₀ (pow_ne_zero 2 (denom_ne_zero g τ))]

lemma root_smul_of_mem {g : SL(2, ℤ)} (hg : g ∈ Γ(2)) (v : Row 2) (τ : ℍ) :
    root v (g • τ) = root v τ * denom g τ ^ 2 := by
  rw [root_smul, show red 2 g = 1 from hg, Matrix.SpecialLinearGroup.coe_one,
    Matrix.vecMul_one]

def rootGap (τ : ℍ) := root halfOne τ - root halfTau τ
def modularLambda (τ : ℍ) := (root halfSum τ - root halfTau τ) / rootGap τ

lemma root_sub_ne_zero {v w : Row 2} (hv : v ≠ 0) (hw : w ≠ 0) (h : v ≠ w) (τ : ℍ) :
    root v τ - root w τ ≠ 0 :=
  sub_ne_zero.mpr fun e => h (row_eq_of_root_eq hv hw e)

lemma rootGap_ne_zero (τ : ℍ) : rootGap τ ≠ 0 := root_sub_ne_zero halfOne_ne_zero halfTau_ne_zero (by decide) τ

lemma lambda_ne_zero (τ : ℍ) : modularLambda τ ≠ 0 :=
  div_ne_zero (root_sub_ne_zero halfSum_ne_zero halfTau_ne_zero (by decide) τ) (rootGap_ne_zero τ)

lemma lambda_ne_one (τ : ℍ) : modularLambda τ ≠ 1 := by
  rw [modularLambda, Ne, div_eq_one_iff_eq (rootGap_ne_zero τ), rootGap, sub_left_inj, ← sub_eq_zero]
  exact root_sub_ne_zero halfSum_ne_zero halfOne_ne_zero (by decide) τ

lemma hol [Weighted] : MDiff modularLambda :=
  ((mdifferentiable_root halfSum_ne_zero).sub (mdifferentiable_root halfTau_ne_zero)).div ((mdifferentiable_root halfOne_ne_zero).sub (mdifferentiable_root halfTau_ne_zero)) rootGap_ne_zero

lemma lambda_invariant {g : SL(2, ℤ)} (hg : g ∈ Γ(2)) (τ : ℍ) : modularLambda (g • τ) = modularLambda τ := by
  unfold modularLambda rootGap
  rw [root_smul_of_mem hg, root_smul_of_mem hg, root_smul_of_mem hg, ← sub_mul, ← sub_mul,
    mul_div_mul_right _ _ (pow_ne_zero 2 (denom_ne_zero g τ))]

/-! ### Put the cubic in Legendre coordinates -/

def root₀ (z : ℂ) := -(z + 1) / 3
def root₁ (z : ℂ) := (2 - z) / 3
def legendreG₂ (z : ℂ) := 4 * (z^2 - z + 1) / 3
def legendreG₃ (z : ℂ) := -4 * (z + 1) * (2 - z) * (2*z - 1) / 27

lemma legendre_of_roots {a b c u v rootGap z : ℂ}
    (ha : 4*a^3 - u*a - v = 0)
    (hb : 4*b^3 - u*b - v = 0)
    (hc : 4*c^3 - u*c - v = 0)
    (hab : b - a ≠ 0) (hac : c - a ≠ 0) (hbc : c - b ≠ 0)
    (hd : b - a = rootGap) (hz : c - a = z*rootGap) :
    a = root₀ z * rootGap ∧ b = root₁ z * rootGap ∧ u = legendreG₂ z * rootGap^2 ∧ v = legendreG₃ z * rootGap^3 := by
  have hu : u = 4*(a^2 + a*b + b^2) := by
    apply mul_left_cancel₀ hab
    linear_combination ha - hb
  have huc : u = 4*(a^2 + a*c + c^2) := by
    apply mul_left_cancel₀ hac
    linear_combination ha - hc
  have habc : a + b + c = 0 := by
    apply mul_left_cancel₀ hbc
    linear_combination hu/4 - huc/4
  have hr : a = root₀ z * rootGap := by
    unfold root₀
    linear_combination habc/3 - hd/3 - hz/3
  have hs : b = root₁ z * rootGap := by
    unfold root₁
    linear_combination habc/3 + 2*hd/3 - hz/3
  rw [hr, hs] at hu
  have hp : u = legendreG₂ z * rootGap^2 := by rw [hu]; unfold legendreG₂ root₀ root₁; ring
  rw [hr, hp] at ha
  refine ⟨hr, hs, hp, ?_⟩
  unfold legendreG₂ root₀ at ha
  unfold legendreG₃
  linear_combination -ha

lemma legendre (τ : ℍ) :
    root halfTau τ = root₀ (modularLambda τ) * rootGap τ ∧ root halfOne τ = root₁ (modularLambda τ) * rootGap τ ∧
    (stdPair τ).g₂ = legendreG₂ (modularLambda τ) * rootGap τ ^ 2 ∧ (stdPair τ).g₃ = legendreG₃ (modularLambda τ) * rootGap τ ^ 3 :=
  legendre_of_roots (cubic_eq_zero halfTau_ne_zero τ) (cubic_eq_zero halfOne_ne_zero τ) (cubic_eq_zero halfSum_ne_zero τ)
    (rootGap_ne_zero τ) (root_sub_ne_zero halfSum_ne_zero halfTau_ne_zero (by decide) τ) (root_sub_ne_zero halfSum_ne_zero halfOne_ne_zero (by decide) τ)
    rfl (div_mul_cancel₀ _ (rootGap_ne_zero τ)).symm

lemma legendre_invariant (z rootGap : ℂ) (hd : rootGap ≠ 0) :
    invariant (legendreG₂ z * rootGap^2) (legendreG₃ z * rootGap^3) =
      256 * (z^2 - z + 1)^3 / (z^2 * (z - 1)^2) := by
  have hdsc : disc (legendreG₂ z) (legendreG₃ z) = 16 * (z^2 * (z - 1)^2) := by
    unfold disc legendreG₂ legendreG₃
    ring
  have hscale : disc (legendreG₂ z * rootGap^2) (legendreG₃ z * rootGap^3) = rootGap^6 * disc (legendreG₂ z) (legendreG₃ z) := by
    unfold disc
    ring
  have hc : rootGap^6 * 16 ≠ 0 := mul_ne_zero (pow_ne_zero 6 hd) (by norm_num)
  rw [invariant, hscale, hdsc, ← mul_assoc (rootGap^6) 16,
    show 1728 * (legendreG₂ z * rootGap^2)^3 = rootGap^6 * 16 * (256 * (z^2 - z + 1)^3) by unfold legendreG₂; ring,
    mul_div_mul_left _ _ hc]

lemma j_eq_legendre (τ : ℍ) :
    j τ = 256 * (modularLambda τ ^ 2 - modularLambda τ + 1) ^ 3 / (modularLambda τ ^ 2 * (modularLambda τ - 1)^2) := by
  obtain ⟨-, -, h2, h3⟩ := legendre τ
  rw [j_pairJ, pairJ, h2, h3, legendre_invariant _ _ (rootGap_ne_zero τ)]

/-! ### Fibers and freeness -/

lemma mem_level_two (g : SL(2, ℤ)) (τ : ℍ)
    (hr : root halfTau (g • τ) = root halfTau τ * denom g τ ^ 2)
    (hs : root halfOne (g • τ) = root halfOne τ * denom g τ ^ 2) :
    g ∈ Γ(2) := by
  rw [root_smul, mul_left_inj' (pow_ne_zero 2 (denom_ne_zero g τ))] at hr hs
  have er := row_eq_of_root_eq (deck_ne halfTau_ne_zero _) halfTau_ne_zero hr
  have es := row_eq_of_root_eq (deck_ne halfOne_ne_zero _) halfOne_ne_zero hs
  change red 2 g = 1
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [halfTau, Matrix.vecMul, dotProduct] using congrFun er 0
  · simpa [halfTau, Matrix.vecMul, dotProduct] using congrFun er 1
  · simpa [halfOne, Matrix.vecMul, dotProduct] using congrFun es 0
  · simpa [halfOne, Matrix.vecMul, dotProduct] using congrFun es 1

lemma plus_minus (a : ℤ) (h : (a : ZMod 2) = 1) :
    (a : ZMod 4) = 1 ∨ ((-a : ℤ) : ZMod 4) = 1 := by
  rw [← Int.cast_one (R := ZMod 2), ZMod.intCast_eq_intCast_iff'] at h
  rw [← Int.cast_one (R := ZMod 4), ZMod.intCast_eq_intCast_iff',
    ZMod.intCast_eq_intCast_iff']
  omega

lemma deck_orbit (g : SL(2, ℤ)) (hg : g ∈ Γ(2)) (τ : ℍ) :
    ∃ γ : Deck, γ • τ = g • τ := by
  rcases plus_minus _ (Gamma_mem.mp hg).1 with h|h
  · exact ⟨⟨g, hg, h⟩, rfl⟩
  · have hg' : -g ∈ Γ(2) := by
      simpa [CharTwo.neg_eq] using hg
    exact ⟨⟨-g, hg', h⟩, ModularGroup.SL_neg_smul g τ⟩

lemma fiber (τ υ : ℍ) : modularLambda τ = modularLambda υ ↔ ∃ g : Deck, g • τ = υ := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (rootGap υ / rootGap τ) (by decide : 0 < 2)
    have hn : t ≠ 0 := by
      intro hz
      apply div_ne_zero (rootGap_ne_zero υ) (rootGap_ne_zero τ)
      rw [← ht, hz]
      simp
    replace ht : rootGap υ = t^2 * rootGap τ := (div_eq_iff (rootGap_ne_zero τ)).mp ht.symm
    obtain ⟨rτ, sτ, pτ, qτ⟩ := legendre τ
    obtain ⟨rυ, sυ, pυ, qυ⟩ := legendre υ
    have hscale : LatticeScale (stdPair υ) (stdPair τ) t := by
      apply LatticeScale.of_coeffs hn
      · rw [pτ, pυ, h, ht, eq_div_iff (pow_ne_zero _ hn)]
        ring
      · rw [qτ, qυ, h, ht, eq_div_iff (pow_ne_zero _ hn)]
        ring
    obtain ⟨g, hgy, hg⟩ := hscale.modular
    have hg2 : g ∈ Γ(2) := by
      apply mem_level_two g τ
      · rw [hgy, hg, rτ, rυ, h, ht]; ring
      · rw [hgy, hg, sτ, sυ, h, ht]; ring
    rw [← hgy]; exact deck_orbit g hg2 τ
  · rintro ⟨g, rfl⟩
    exact (lambda_invariant g.property.1 τ).symm

lemma free (γ : Deck) (τ : ℍ) (h : γ • τ = τ) : γ = 1 := by
  rcases γ with ⟨g, hg⟩
  change g • τ = τ at h
  have hd : rootGap (g • τ) = rootGap τ * denom g τ ^ 2 := by
    unfold rootGap
    rw [root_smul_of_mem hg.1, root_smul_of_mem hg.1, ← sub_mul]
  have he : denom g τ ^ 2 = 1 ^ 2 := by
    apply mul_left_cancel₀ (rootGap_ne_zero τ)
    rw [← hd, h, one_pow, mul_one]
  have ha := MixedTate.Elliptic.denom_mul g τ
  rw [h] at ha
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he'|he'
  · rw [he'] at ha
    rw [denom_SL] at he'
    have ht : g 0 0 = 1 ∧ g 0 1 = 0 := indep_int τ (by simpa using ha.symm)
    have hb : g 1 0 = 0 ∧ g 1 1 = 1 := indep_int τ (by simpa using he')
    refine Subtype.ext (show g = 1 from ?_)
    simpa [Matrix.SpecialLinearGroup.ext_iff] using And.intro ht hb
  · rw [he'] at ha
    have ht : g 0 0 = -1 ∧ g 0 1 = 0 := indep_int τ (by simpa using ha.symm)
    exact False.elim ((by decide : ((-1 : ℤ) : ZMod 4) ≠ 1) (ht.1 ▸ hg.2))

/-! ### Local charts -/

open scoped MixedTate.Rankin in
lemma apart (τ : ℍ) : ∃ U ∈ 𝓝 τ,
    ∀ (g : Deck), ((fun x => g • x) '' U ∩ U).Nonempty → g = 1 := by
  obtain ⟨U, hU, h⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self SL(2, ℤ) τ
  exact ⟨U, hU, fun g e => free g τ (h g.val e)⟩

section
variable [Weighted]

lemma chart (τ : ℍ) : ChartAt (modularLambda ∘ ofComplex) (τ : ℂ) := by
  obtain ⟨U, hU, hu⟩ := apart τ
  have an := (UpperHalfPlane.mdifferentiable_iff.mp hol).analyticAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds τ.im_pos)
  refine chartAt_of_univalent_complex an
    (isOpenEmbedding_coe.isOpenMap.image_mem_nhds hU) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
  rw [Function.comp_apply, Function.comp_apply, ofComplex_apply, ofComplex_apply,
    fiber] at e
  obtain ⟨g, hg⟩ := e
  rw [hu g ⟨y, ⟨x, hx, hg⟩, hy⟩, one_smul] at hg
  rw [hg]

lemma der_ne (τ : ℍ) : deriv (modularLambda ∘ ofComplex) (τ : ℂ) ≠ 0 := by
  obtain ⟨e, he, eq⟩ := chart τ
  rw [← eq]
  exact (map_ne_zero_iff _ (e.fderivEquivC he).injective).mpr (one_ne_zero (α := ℂ))

lemma openMap : IsOpenMap modularLambda := by
  rw [isOpenMap_iff_nhds_le]
  intro τ
  have : ChartAt modularLambda τ := ((chart τ).comp (chart_upper_coe τ)).congr
    (.of_forall (fun _ => by simp))
  exact this.map_nhds.ge

end

/-! ### Height bound -/

open Function.Periodic (qParam)
open scoped Real

lemma tendsto_q_mul_j : Tendsto (fun τ : ℍ => qParam 1 τ * j τ) atImInfty (𝓝 1) := by
  have h := (limit_E₄.pow 3).div
    ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow one_ne_zero
  rw [one_pow, div_self one_ne_zero] at h
  refine h.congr fun τ => ?_
  rw [j, ModularForm.discriminant_eq_q_prod, ← mul_div_assoc,
    mul_div_mul_left _ _ (Function.Periodic.qParam_ne_zero _)]
  rfl

lemma one_le_high {z : ℂ} (hz : z ≠ 0) : 1 ≤ high z := by
  rcases le_total 1 ‖z‖ with h|h
  · exact le_sup_of_le_left h
  · exact le_sup_of_le_right (le_sup_of_le_left ((one_le_inv₀ (norm_pos_iff.mpr hz)).mpr h))

lemma j_bound (τ : ℍ) : ‖j τ‖ ≤ 6912 * (high (modularLambda τ)) ^ 10 := by
  rw [j_eq_legendre]
  have h1 := one_le_high (lambda_ne_zero τ)
  generalize modularLambda τ = z at *
  have h0 : 0 < high z := zero_lt_one.trans_le h1
  have hz : ‖z‖ ≤ high z := le_sup_left
  have hp : ‖z^2 - z + 1‖ ≤ 3 * (high z)^2 := by
    grw [norm_add_le, norm_sub_le, norm_pow, hz, norm_one]
    linarith [show high z ≤ (high z)^2 from le_self_pow₀ h1 (by decide)]
  rw [norm_div, norm_mul, Complex.norm_ofNat, norm_pow,
    norm_mul, norm_pow, norm_pow, div_eq_mul_inv, mul_inv, ← inv_pow, ← inv_pow]
  have hiz : ‖z‖⁻¹ ≤ high z := le_sup_of_le_right le_sup_left
  have hiz1 : ‖z - 1‖⁻¹ ≤ high z := le_sup_of_le_right le_sup_right
  grw [hp, hiz, hiz1]
  exact le_of_eq (by ring)

lemma cusp : ∃ C : ℝ, ∀ (g : SL(2, ℤ)) (τ : ℍ),
    π/5 * τ.im ≤ Real.log (high (modularLambda (g • τ))) + C := by
  have h : ∀ᶠ τ : ℍ in atImInfty, 1/2 ≤ ‖qParam 1 τ * j τ‖ :=
    tendsto_q_mul_j.norm.eventually (le_mem_nhds (by rw [norm_one]; norm_num))
  obtain ⟨B, hB⟩ := eventually_atTop.mp (eventually_comap.mp h)
  refine ⟨max ((Real.log 6912 - Real.log (1/2))/10) (π/5 * B), fun g τ => ?_⟩
  have hh := one_le_high (lambda_ne_zero (g • τ))
  have hh0 := zero_lt_one.trans_le hh
  rcases le_total B τ.im with hτ|hτ
  · have hq := hB τ.im hτ τ rfl
    rw [norm_mul, Function.Periodic.norm_qParam, div_one, ← j_smul g] at hq
    grw [j_bound] at hq
    have := Real.log_le_log (by norm_num) hq
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at this
    grw [← le_max_left]
    rw [show Complex.im ↑τ = τ.im from rfl] at this
    linear_combination this/10
  · grw [← le_max_right, hτ]
    exact le_add_of_nonneg_left (Real.log_nonneg hh)

/-! ### Surjectivity -/

open ModularGroup

open scoped MixedTate.Rankin in
lemma quotient [Weighted] (S : Set ℂ) (hS : ∀ z, z ∈ S ↔ z ≠ 0 ∧ z ≠ 1) :
    IsQuotientCoveringMap (Set.codRestrict modularLambda S
      (fun τ => (hS _).mpr ⟨lambda_ne_zero τ, lambda_ne_one τ⟩)) Deck := by
  have c : IsConnected S := by
    rw [show S = {0, 1}ᶜ by ext; simp [hS]]
    exact Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      ((Set.countable_singleton _).insert _)
  let := isConnected_iff_connectedSpace.mp c
  let f := Set.codRestrict modularLambda S (fun τ => (hS _).mpr ⟨lambda_ne_zero τ, lambda_ne_one τ⟩)
  have of' : IsOpenMap f := openMap.codRestrict _
  have cf : Continuous f := hol.continuous.subtype_mk _
  suffices hc : IsClosed (Set.range f) by
    have hr : Set.range f = Set.univ := IsClopen.eq_univ ⟨hc, of'.isOpen_range⟩ (Set.range_nonempty f)
    refine ⟨of'.isQuotientMap cf (Set.range_eq_univ.mp hr), inferInstance, ?_, apart⟩
    intro τ υ
    rw [Subtype.ext_iff, eq_comm]
    exact fiber υ τ
  have ch : Continuous (fun z : S => Real.log (high z)) := by
    have h0 (z : S) := ((hS _).mp z.property).1
    have h1 (z : S) := ((hS _).mp z.property).2
    have hn := (continuous_subtype_val (p := (· ∈ S))).norm
    apply Continuous.log
    · exact hn.max ((hn.inv₀ (fun z => norm_ne_zero_iff.mpr (h0 z))).max
        ((continuous_subtype_val.sub continuous_const).norm.inv₀
          (fun z => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h1 z)))))
    · exact fun z => (zero_lt_one.trans_le (one_le_high (h0 z))).ne'
  obtain ⟨C, hC⟩ := cusp
  rw [isClosed_iff_frequently]
  intro z hz
  obtain ⟨H, hzH⟩ := exists_gt (Real.log (high z))
  let D := truncatedFundamentalDomain ((H+C)/(π/5))
  let tile (q : SL(2, ℤ) ⧸ Deck) (τ : ℍ) := f (q.out⁻¹ • τ)
  have hclosed : IsClosed (⋃ q, tile q '' D) :=
    isClosed_iUnion_of_finite fun q =>
      ((isCompact_truncatedFundamentalDomain _).image (cf.comp (continuous_const_smul _))).isClosed
  suffices z ∈ ⋃ q, tile q '' D by
    obtain ⟨q, τ, -, e⟩ := Set.mem_iUnion.mp this
    exact ⟨_, e⟩
  apply isClosed_iff_frequently.mp hclosed
  apply (hz.and_eventually (ch.continuousAt.eventually (ge_mem_nhds hzH))).mono
  rintro _ ⟨⟨τ, rfl⟩, hτ⟩
  obtain ⟨g, hg⟩ := exists_smul_mem_fd τ
  apply Set.mem_iUnion.mpr
  refine ⟨g, g • τ, ⟨hg, (le_div_iff₀' (by positivity)).mpr ?_⟩, ?_⟩
  · apply (hC g⁻¹ _).trans
    rw [inv_smul_smul]
    exact add_le_add_left hτ C
  · obtain ⟨γ, hγ⟩ := QuotientGroup.mk_out_eq_mul Deck g
    unfold tile
    rw [hγ, mul_inv_rev, mul_smul, inv_smul_smul]
    exact Subtype.ext (lambda_invariant (γ⁻¹).property.1 τ)

lemma isLambda [Weighted] : Lambda modularLambda where
  hol := UpperHalfPlane.mdifferentiable_iff.mp hol
  ne_zero := lambda_ne_zero
  ne_one := lambda_ne_one
  fiber := fiber
  free := free
  der_ne := der_ne
  cusp g := by
    obtain ⟨C, hC⟩ := cusp
    exact ⟨π/5, by positivity, C, fun τ _ => hC g τ⟩
  qcov := quotient
  surj z hz hz' := by
    obtain ⟨τ, hτ⟩ := (quotient {z | z ≠ 0 ∧ z ≠ 1} (fun _ => .rfl)).surjective ⟨z, hz, hz'⟩
    exact ⟨τ, congrArg Subtype.val hτ⟩

end HalfPeriod

public theorem ExistsLambda.of_estimates [MixedTate.Elliptic.Weighted] : ExistsLambda :=
  ⟨_, HalfPeriod.isLambda⟩

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
