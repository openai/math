module

public import OAI.NumberTheory.Vojta.Geometry.Counting.Discriminant
public import OAI.NumberTheory.Transcendence.Arith.Place.Value
import OAI.NumberTheory.Transcendence.Geo.Deligne.Excise
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
import OAI.NumberTheory.Vojta.Geometry.Scheme.Separated

/-! Basic properties of the contact indicator. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry

open CategoryTheory Limits AlgebraicGeometry NumberField Filter
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}} {π : X ⟶ Sp K}
variable {F : Type} [Field F] [NumberField F]

lemma logDiscr_nonneg : 0 ≤ logDiscr F := by
  unfold logDiscr
  apply div_nonneg _ (by positivity)
  refine Real.log_nonneg ?_
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)

/-- Existence and uniqueness of the extension of a valued point
when the base is affine, provided values from the base lie in
the valuation ring. -/
lemma extends_affine {X' : Scheme.{0}} {A : Type} [CommRing A]
    {E : Type} [Field E] (R : ValuationSubring E)
    (p : X' ⟶ Sp A) [IsProper p] (x : X'.pt E)
    (h : ∀ a, (p.pt x).toRingHom a ∈ R) :
    ∃! y : X'.pt R, y.map R.subtype = x := by
  let φ : A →+* R := (p.pt x).toRingHom.codRestrict R h
  have ww : p.pt x = (Sp.pt φ).map (algebraMap R E) := by
    rw [Sp.pt_map]
    exact (Sp.pt_toRingHom _).symm
  obtain ⟨z, ⟨-, hz⟩, -⟩ := p.existsUnique_val _ _ ww
  have := sep_of_sep p
  exact ⟨z, hz, fun _ h => pt_unique R.subtype Subtype.val_injective (h.trans hz.symm)⟩

/-- Valuation subring at a finite place. -/
abbrev finRing (w : FinPlace F) : ValuationSubring F := (w.valuation F).valuationSubring

lemma mem_finRing (w : FinPlace F) (a : F) :
    a ∈ finRing w ↔ w.abv a ≤ 1 :=
  (w.abv_le_one_iff _).symm

lemma val_unit (w : FinPlace F) (a : finRing w) :
    IsUnit a ↔ 1 ≤ w.abv a := by
  rw [← map_one w.abv, w.abv_le_iff, map_one, ← not_iff_not, not_le]
  exact Valuation.Integer.not_isUnit_iff_valuation_lt_one

namespace ReductionModel

variable (M : ReductionModel π) (D : Set X) (x : X.pt F)

omit [NumberField F] in
lemma base_j (a : countingBase M.S) :
    (M.model.pt (M.j.pt x)).toRingHom a = (π.pt x).toRingHom a := by
  rw [← Scheme.pt.pt_comp, M.pb.w, Scheme.pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt]
  rfl

lemma extension {w : FinPlace F} (hw : w.comap (π.pt x).toRingHom ∉ M.S) :
    ∃! y : M.Y.pt (finRing w), y.map (finRing w).subtype = M.j.pt x :=
  extends_affine (finRing w) M.model (M.j.pt x) fun a => by
    rw [mem_finRing, M.base_j, ← FinPlace.abv_comap, FinPlace.abv_le_one_iff]
    exact a.property _ hw

lemma contact_iff {w : FinPlace F} (hw : w.comap (π.pt x).toRingHom ∉ M.S)
    (y : M.Y.pt (finRing w)) (hy : y.map (finRing w).subtype = M.j.pt x) :
    M.contact D x w ↔ y.support ∈ M.boundary D := by
  refine ⟨?_, fun h => ⟨hw, y, hy, h⟩⟩
  rintro ⟨-, z, hz, e⟩
  rwa [(M.extension x hw).unique hy hz]

lemma frac : IsFractionRing (countingBase M.S) K := by
  infer_instance

lemma preimmersion : IsPreimmersion M.j := by
  let := M.frac
  refine MorphismProperty.of_isPullback (P := @IsPreimmersion) M.pb.flip ?_
  exact IsPreimmersion.of_isLocalization (S := K) (nonZeroDivisors (countingBase M.S))

lemma preimage_boundary (hD : IsClosed D) : M.j ⁻¹' M.boundary D = D := by
  let := M.preimmersion
  rw [boundary, ← M.j.isEmbedding.isInducing.closure_eq_preimage_closure_image, hD.closure_eq]

end ReductionModel

lemma countingBase_finiteType (S : Finset (FinPlace K)) :
    Algebra.FiniteType ℤ (countingBase S) := by
  obtain ⟨n, hn, h⟩ := FinPlace.exists_common_principal_pow K
  choose f hf using h
  have flt (v : FinPlace K) : v.abv (f v) < 1 := by
    rw [v.abv_of_span_eq_pow (hf v)]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.one_lt_step hn.ne')
  have fnz (v : FinPlace K) : (f v : K) ≠ 0 := by
    rw [Ne, ← v.abv.eq_zero]
    rw [v.abv_of_span_eq_pow (hf v)]
    exact inv_ne_zero (pow_ne_zero n v.step_pos.ne')
  let a : K := ∏ v ∈ S, (f v : K)
  have anz : a ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun v _ => fnz v)
  have alt (v : FinPlace K) (hv : v ∈ S) : v.abv a < 1 := by
    unfold a
    rw [map_prod, Finset.prod_eq_single_of_mem v hv]
    · exact flt v
    · intro w _ h
      exact FinPlace.abv_of_span_eq_pow_ne (hf w) h.symm
  have aeq (v : FinPlace K) (hv : v ∉ S) : v.abv a = 1 := by
    unfold a
    rw [map_prod]
    exact Finset.prod_eq_one fun w hw =>
      FinPlace.abv_of_span_eq_pow_ne (hf w) (ne_of_mem_of_not_mem hw hv).symm

  refine Algebra.FiniteType.trans (S := 𝓞 K) inferInstance ?_
  rw [← Subalgebra.fg_iff_finiteType, Subalgebra.fg_def]
  refine ⟨{a⁻¹}, Set.finite_singleton _, le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    intro v hv
    rw [← FinPlace.abv_le_one_iff, map_inv₀, aeq v hv, inv_one]
  intro x hx
  have sx : ∀ᶠ i : ℕ in atTop, ∀ v ∈ S, v.abv (x * a^i) ≤ 1 := by
    rw [eventually_all_finset]
    intro v hv
    simp_rw [map_mul, map_pow]
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (v.abv.nonneg _) (alt v hv)).const_mul (v.abv x)
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds one_pos)
  obtain ⟨i, hi⟩ := sx.exists
  have : _root_.IsIntegral ℤ (x * a^i) := by
    rw [FinPlace.isIntegral_iff]
    intro v
    by_cases hv : v ∈ S
    · exact hi _ hv
    rw [map_mul, map_pow, aeq v hv, one_pow, mul_one, FinPlace.abv_le_one_iff]
    exact hx _ hv
  let y : 𝓞 K := ⟨_, this⟩
  have e : x = algebraMap (𝓞 K) K y * (a⁻¹)^i := by
    change x = x * _ * _
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ anz, one_pow, mul_one]
  rw [e]
  exact mul_mem (Subalgebra.algebraMap_mem _ _)
    (pow_mem (Algebra.subset_adjoin (Set.mem_singleton a⁻¹)) _)

namespace ReductionModel

variable (M : ReductionModel π) (D : Set X) (x : X.pt F)

/-- Local count at the normalization compatible with place weights. -/
def localCount (v : Place F) : ℝ :=
  match v with
  | .inf _ => 0
  | .fin w => if M.contact D x w then Real.log w.step else 0

lemma localCount_nonneg (v : Place F) : 0 ≤ M.localCount D x v := by
  cases v with
  | inf _ => exact le_rfl
  | fin w =>
    unfold localCount
    exact ite_nonneg (Real.log_nonneg w.one_lt_step.le) le_rfl

lemma count_eq_mean : M.count D x = ∑ᶠ v : Place F, v.weight * M.localCount D x v := by
  let f := fun v : Place F => v.weight * M.localCount D x v
  have : M.count D x = ∑ᶠ w, f (Place.fin w) := by
    rw [count, div_eq_mul_inv, finsum_mul]
    refine finsum_congr fun w => ?_
    unfold f
    by_cases h : M.contact D x w
    · simp only [h, ite_true, localCount, ← w.step_pow_deg, Real.log_pow, Place.weight,
        Place.deg_fin]
      ring
    · simp [h, localCount]
  rw [this, ← finsum_mem_range (g := Place.fin) (f := f) (fun _ _ => Place.fin.inj)]
  refine finsum_congr fun v => ?_
  cases v <;> simp [f, localCount]

lemma count_nonneg : 0 ≤ M.count D x := by
  rw [count_eq_mean]
  exact finsum_nonneg fun v => mul_nonneg v.weight_pos.le (M.localCount_nonneg D x v)

lemma count_empty : M.count ∅ x = 0 := by
  simp [count, contact, boundary]

end ReductionModel
end OAI.NumberTheory.Vojta.Geometry
