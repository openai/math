module

public import OAI.NumberTheory.Langlands.Period.Classic.Completion
public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Base
import Mathlib.Analysis.Normed.Group.Quotient
import OAI.NumberTheory.Langlands.Witt.Laurent.PAdic
import OAI.NumberTheory.Langlands.TeichMul

/-!
# Specialization

The specialization map on A_inf[1/p] extends to the FF Banach ring W.
Key: from norm ≤1 in W (Gauss) we obtain norm ≤1 in the quotient (p-adic).
This gives integral specialization too: the closed unit ball maps into S.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Rocks

open ArithmeticGeometry.Langlands

open Period.Classic
open Witt.Laurent
open Filter Topology

/-! ## The rational quotient by [p♭] as a Banach ring

`Q p` = A_inf[1/p], `post p` = [p♭], `beta p` = `of (post p)`.
Multiplication by [p♭] is isometric in the p-adic norm.
S identifies with the closed unit ball of the quotient.
-/

open scoped Witt.Laurent.PAdic

variable (p : ℕ) [Fact p.Prime]

public def J : Ideal (Q p) := Ideal.span {of (post p)}
public abbrev RationalSeam := Q p ⧸ J p
public def q : Q p →ₐ[ℚ_[p]] RationalSeam p := Ideal.Quotient.mkₐ _ _

variable {p}

private lemma q_eq_zero (x : Q p) : q p x = 0 ↔ of (post p) ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

private lemma pFlat_ne (p : ℕ) [Fact p.Prime] : Tilt.pFlat p ≠ 0 :=
  norm_pos_iff.mp (by rw [Tilt.norm_pFlat]; exact inv_pos.mpr (pos p))

private lemma norm_post_mul (x : Q p) : ‖of (post p) * x‖ = ‖x‖ := by
  have h : (of (post p)).ord = ↑(0 : ℤ) :=
    ord_eq_iff.mpr ⟨fil_of _, by
      change (teich p (Tilt.pFlat p)).digit 0 ≠ 0
      rw [digit_teich, ite_eq_left rfl]
      exact pFlat_ne p⟩
  rw [norm_mul_eq, norm_eq_zpow h, neg_zero, zpow_zero, one_mul]

local instance : IsClosed (J p : Set (Q p)) := by
  let f : Q p → Q p := (of (post p) * ·)
  have iso : Isometry f := Isometry.of_dist_eq fun x y => by
    simp only [f, dist_eq_norm, ← mul_sub, norm_post_mul]
  have eq : (J p : Set (Q p)) = Set.range f := by
    ext x
    exact Ideal.mem_span_singleton.trans (exists_congr fun _ => eq_comm)
  rw [eq]
  exact iso.isClosedEmbedding.isClosed_range

private lemma norm_le_one (x : Q p) : ‖x‖ ≤ 1 ↔ ∃ a, of a = x := by
  rw [← fil_zero_iff, fil_iff_norm_le, radius_coe, neg_zero, zpow_zero]

private lemma discrete (x : Q p) (h : ‖x‖ < p) : ‖x‖ ≤ 1 := by
  rw [norm_le_one, ← fil_zero_iff, ← le_ord_iff]
  have ho : ↑(-1 : ℤ) < x.ord := by
    apply (radius_strictAnti p).lt_iff_gt.mp
    rwa [radius_coe, neg_neg, zpow_one]
  simpa only [WithTop.succ_coe, Order.succ_eq_add_one, neg_add_cancel]
    using Order.succ_le_of_lt ho

private lemma contraction : (J p).comap of = postIdeal p := by
  ext a
  rw [Ideal.mem_comap, J, postIdeal, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  refine ⟨?_, fun h => map_dvd of h⟩
  rintro ⟨x, hx⟩
  have hx' : ‖x‖ ≤ 1 := by
    rw [← norm_post_mul x, ← hx, norm_le_one]
    exact ⟨a, rfl⟩
  obtain ⟨b, rfl⟩ := (norm_le_one x).mp hx'
  exact ⟨b, of_injective (by rw [map_mul]; exact hx)⟩

variable (p) in
public def j : Seam p →ₐ[ℤ_[p]] RationalSeam p :=
  Ideal.quotientMapₐ _ (IsScalarTower.toAlgHom _ _ _) contraction.ge

public lemma j_injective : Function.Injective (j p) :=
  Ideal.quotientMap_injective' (H := contraction.ge) contraction.le

public lemma q_of (a : AinfC p) : q p (of a) = j p (toSeam p a) := by rfl

private lemma norm_j (x : Seam p) : ‖j p x‖ ≤ 1 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (Ideal.Quotient.norm_mk_le (J p) (of a)).trans ((norm_le_one _).mpr ⟨a, rfl⟩)

private lemma integral {x : RationalSeam p} (h : ‖x‖ ≤ 1) : x ∈ Set.range (j p) := by
  obtain ⟨r, e, hr⟩ := Ideal.Quotient.norm_mk_lt x (sub_pos.mpr (h.trans_lt (gtOne p)))
  rw [add_sub_cancel] at hr
  obtain ⟨a, rfl⟩ := (norm_le_one _).mp (discrete r hr)
  exact ⟨toSeam p a, e⟩

private lemma norm_scale (x : RationalSeam p) (n : ℕ) :
    ‖(p : RationalSeam p) ^ n * x‖ = (p : ℝ)⁻¹ ^ n * ‖x‖ := by
  rw [← Padic.norm_p, ← norm_pow, ← norm_smul, Algebra.smul_def, map_pow, map_natCast]

public lemma sep (x : RationalSeam p)
    (h : ∀ n : ℕ, ∃ y, x = (p : RationalSeam p) ^ n * j p y) : x = 0 := by
  refine norm_le_zero_iff.mp (ge_of_tendsto' (decay p) ?_)
  intro n
  obtain ⟨y, e⟩ := h n
  rw [e, norm_scale]
  exact mul_le_of_le_one_right (pow_nonneg (inv_pos.mpr (pos p)).le _) (norm_j y)

public lemma clear (x : RationalSeam p) :
    ∃ n : ℕ, (p : RationalSeam p) ^ n * x ∈ Set.range (j p) := by
  have h := (decay p).mul_const ‖x‖
  rw [zero_mul] at h
  obtain ⟨n, hn⟩ := (h.eventually_lt_const zero_lt_one).exists
  exact ⟨n, integral ((norm_scale x n).trans_le hn.le)⟩

/-! ## Extension over W -/

-- General extension criterion: scale into the unit ball for uniform
-- continuity; after extension use clopenness for the bound.
private lemma extend_bounded
    {K : Type*} [NontriviallyNormedField K]
    {A : Type*} [CommRing A] [Algebra K A]
    {D : Type*} [NormedCommRing D] [NormedAlgebra K D] [IsUltrametricDist D]
    {E : Type*} [NormedCommRing E] [NormedAlgebra K E] [CompleteSpace E]
    (i : A →ₐ[K] D) (hi : DenseRange i)
    (f : A →ₐ[K] E) (hf : ∀ a, ‖i a‖ ≤ 1 → ‖f a‖ ≤ 1) :
    ∃ g : D →ₐ[K] E, (∀ a, g (i a) = f a) ∧ (∀ x, ‖x‖ ≤ 1 → ‖g x‖ ≤ 1) := by
  let := PseudoMetricSpace.induced i inferInstance
  have ui : IsUniformInducing i :=
    (Isometry.of_dist_eq (f := i) fun _ _ => rfl).isUniformInducing
  have uc : UniformContinuous f := by
    refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
    obtain ⟨c, hc, h⟩ := NormedField.exists_norm_lt K hε
    refine ⟨_, hc, fun {a b} (hab : dist (i a) (i b) < _) => ?_⟩
    have sm := hf (c⁻¹ • (a - b))
    simp only [map_smul, map_sub, norm_smul, norm_inv, inv_mul_le_one₀ hc,
      ← dist_eq_norm] at sm
    exact (sm hab.le).trans_lt h
  let g := IsDenseInducing.extendRingHom
    (i := i.toRingHom) (f := f.toRingHom) ui hi uc
  have cg : Continuous g := (uniformContinuous_uniformly_extend ui hi uc).continuous
  have gi (a) : g (i a) = f a := (ui.isDenseInducing hi).extend_eq uc.continuous a
  have comm (k) : g (algebraMap K D k) = algebraMap K E k := by
    rw [← i.commutes, gi, f.commutes]
  refine ⟨{ g with commutes' := comm }, gi, ?_⟩
  change ∀ x, ‖x‖ ≤ 1 → ‖g x‖ ≤ 1
  intro x
  refine hi.induction_on x ?_ fun a ha => by rw [gi]; exact hf a ha
  simp only [imp_iff_not_or]
  refine IsClosed.union (s₁ := {x | ¬ ‖x‖ ≤ 1}) (s₂ := {x | ‖g x‖ ≤ 1}) ?_
    (isClosed_le cg.norm continuous_const)
  have o : IsOpen {x : D | ‖x‖ ≤ 1} := by
    simpa [Metric.closedBall] using
      IsUltrametricDist.isOpen_closedBall (0 : D) one_ne_zero
  exact o.isClosed_compl

variable [FF.Theory] [FF.WittData]

-- For a Laurent-Witt vector bounded by 1 in W, each digit of negative
-- index is a multiple of p-flat in the closed unit ball of the tilt.
private lemma low (x : Q p) (h : ‖incl p x‖ ≤ 1) (i : ℤ) (hi : i < 0) :
    Tilt.pFlat p ∣ x.digit i := by
  have hp : (p : ℝ) ≤ (p : ℝ) ^ (-i) :=
    (zpow_one _).symm.trans_le (zpow_le_zpow_right₀ (gtOne p).le (by omega))
  have bound : ‖x.digit i‖ ≤ ‖Tilt.pFlat p‖ := by
    rw [Tilt.norm_pFlat, ← mul_one ((p : ℝ)⁻¹), le_inv_mul_iff₀ (pos p)]
    exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans
      ((norm_incl_le ..).mp h i)
  have hn : 0 < ‖(Tilt.pFlat p).val‖ :=
    show 0 < ‖Tilt.pFlat p‖ from norm_pos_iff.mpr (pFlat_ne p)
  refine ⟨⟨(x.digit i).val / (Tilt.pFlat p).val, ?_⟩,
    Subtype.ext (mul_div_cancel₀ _ (norm_pos_iff.mp hn)).symm⟩
  rw [mem_unitBall, norm_div, div_le_one hn]
  exact bound

private lemma remove (x : Q p) (h : ‖incl p x‖ ≤ 1) :
    ∃ y a, of a = x - beta p * y := by
  have aux : ∀ i < 0, ∃ d, x.digit i = Tilt.pFlat p * d := low x h
  choose! d hd using aux
  have van : ∃ b, ∀ i < b, d i = 0 := by
    obtain ⟨c, hc⟩ := x.exists_fil
    refine ⟨min c 0, fun i hi => ?_⟩
    obtain ⟨hi, hi'⟩ := lt_min_iff.mp hi
    exact (mul_eq_zero.mp ((hd i hi').symm.trans (hc i hi))).resolve_left (pFlat_ne p)
  obtain ⟨y, hy⟩ := exists_digit (p := p) d van
  refine ⟨y, fil_zero_iff.mp (fil_sub_iff.mpr fun i hi => ?_)⟩
  rw [beta, digit_teich_mul, hy]
  exact hd i hi

private lemma extension (p : ℕ) [Fact p.Prime] :
    ∃ g : W p →ₐ[ℚ_[p]] RationalSeam p,
      (∀ x, g (incl p x) = q p x) ∧ (∀ x, ‖x‖ ≤ 1 → g x ∈ Set.range (j p)) := by
  have hf (x : Q p) (h : ‖incl p x‖ ≤ 1) : ‖q p x‖ ≤ 1 := by
    obtain ⟨y, a, e⟩ := remove x h
    have h0 : q p (beta p * y) = 0 := (q_eq_zero _).mpr ⟨y, rfl⟩
    rw [← eq_sub_iff_add_eq.mp e, map_add, h0, add_zero, q_of]
    exact norm_j _
  have d : DenseRange (incl p) := FF.B.denseRange_ofLaurent trivial
  obtain ⟨g, hi, hg⟩ := extend_bounded _ d _ hf
  exact ⟨g, hi, fun x hx => integral (hg x hx)⟩

variable (p) in
public def specialize : W p →ₐ[ℚ_[p]] RationalSeam p :=
  (extension p).choose

public lemma specialize_incl (x : Q p) : specialize p (incl p x) = q p x :=
  (extension p).choose_spec.1 x

private lemma specialize_mem {x : W p} (hx : ‖x‖ ≤ 1) :
    specialize p x ∈ Set.range (j p) :=
  (extension p).choose_spec.2 x hx

public lemma specialize_acris {x : W p} (hx : x ∈ Acris p) :
    specialize p x ∈ Set.range (j p) := by
  obtain ⟨f, hf, lim⟩ := hx
  exact specialize_mem (le_of_tendsto' lim.norm (fun n => (hf.bound n).norm))

-- The explicit p-adic congruence follows by passing to the limit in
-- the norm bound for scaled differences of terms in a Cauchy sequence.
public lemma specialize_congr (f : ℕ → Q p) (hf : Period.Classic.Cauchy f)
    (x : W p) (lim : Tendsto (fun m => incl p (f m)) atTop (𝓝 x)) (n : ℕ) :
    ∃ y, specialize p x - q p (f n) = (p : RationalSeam p) ^ n * j p y := by
  have hs : ‖scale p n • (x - incl p (f n))‖ ≤ 1 := by
    refine le_of_tendsto ((lim.sub_const _).const_smul _).norm ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    simpa only [map_smul, map_sub] using (hf.diff n m hm).norm
  obtain ⟨y, hy⟩ := specialize_mem hs
  have e : ((p : ℚ_[p]) ^ n) • j p y = specialize p x - q p (f n) := by
    rw [hy, map_smul, scale, smul_inv_smul₀ (pow_ne_zero n (Period.Classic.ne p)),
      map_sub, specialize_incl]
  rw [Algebra.smul_def, map_pow, map_natCast] at e
  exact ⟨y, e.symm⟩

public lemma specialize_unit (u : (W p)ˣ) (h : ‖(u : W p)‖ ≤ 1)
    (h' : ‖(↑u⁻¹ : W p)‖ ≤ 1) :
    ∃ v : (Seam p)ˣ, specialize p u = j p v := by
  obtain ⟨x, hx⟩ := specialize_mem h
  obtain ⟨y, hy⟩ := specialize_mem h'
  have hxy : x * y = 1 := by
    apply j_injective
    rw [map_mul, hx, hy, ← map_mul, Units.mul_inv, map_one, map_one]
  exact ⟨Units.mkOfMulEqOne x y hxy, hx.symm⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Rocks
