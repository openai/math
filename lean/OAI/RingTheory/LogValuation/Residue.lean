module

public import OAI.RingTheory.LogValuation.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Valuation rings and residue fields for log-valued fields

For `v : LogValuation K Γ` with `K` a field, we expose the mathlib valuation subring
as `v.ring` and its residue field as `v.Residue`. When working over
`k` with trivially valued image (`[v.Trivial k]`), these carry the
natural `k`-algebra structures.

`v.residue : K → v.Residue` is a convenient way to write the residue
without dependent proofs of integrality at every occurrence: use residues of
integral elements and give any others the value zero.
Use `v.residue_eq_iff`, `v.residue_ne_zero_iff`, `v.exists_residue`.

We include functoriality for ring and algebra maps. In particular when
`v : LogValuation K Γ`, `w : LogValuation L Γ`, and `h : ∀ x, w (algebraMap K L x) = v x`,
write

    letI := v.residueAlgebra w h

to install the residue field extension as a local instance. Use
`v.algebraMap_residue` as the rewrite rule describing the map. If both valuations
are trivial over `k` as above and we have `IsScalarTower k K L`, also write

    haveI := v.residueAlgebra_isScalarTower w h k

for compatibility of the three algebra structures. Here, as elsewhere,
keep distinct scalar types and avoid incompatible local choices (e.g., trying
to work with two different extensions `v.Residue → w.Residue`).
-/

@[expose] public section
noncomputable section

namespace OAI.RingTheory.LogValuation

variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  (v : LogValuation K Γ)

/-- The valuation subring, with `x ∈ v.ring` iff `v x ≤ 0`. -/
def ring : ValuationSubring K :=
  { v.toValuation.valuationSubring with carrier := {x | v x ≤ 0} }

@[simp] theorem mem_ring {x : K} : x ∈ v.ring ↔ v x ≤ 0 := Iff.rfl

@[simp] theorem coe_le (x : v.ring) : v x ≤ 0 := x.2

theorem ring_eq_valuationSubring : v.ring = v.toValuation.valuationSubring := rfl

theorem mem_maximalIdeal_iff {x : v.ring} :
    x ∈ IsLocalRing.maximalIdeal v.ring ↔ v x < 0 :=
  Valuation.mem_maximalIdeal_iff K v.toValuation (a := x)

theorem isUnit_iff {x : v.ring} : IsUnit x ↔ v x = 0 := by
  rw [← IsLocalRing.notMem_maximalIdeal, v.mem_maximalIdeal_iff, not_lt]
  exact ⟨fun h ↦ le_antisymm (v.coe_le _) h, fun h ↦ le_of_eq h.symm⟩

/-- The residue field of a log-valued field. -/
abbrev Residue := IsLocalRing.ResidueField v.ring

/-- Residue of an integral element; zero on nonintegral elements. -/
def residue (x : K) : v.Residue :=
  if h : v x ≤ 0 then IsLocalRing.residue _ ⟨x, h⟩ else 0

variable {x y : K}

theorem residue_of_le (h : v x ≤ 0) :
    v.residue x = IsLocalRing.residue v.ring ⟨x, h⟩ := dite_eq_left h

theorem residue_of_pos (h : 0 < v x) : v.residue x = 0 := dite_eq_right (not_le_of_gt h)

@[simp] theorem residue_coe (x : v.ring) :
    v.residue (x : K) = IsLocalRing.residue v.ring x :=
  v.residue_of_le x.2

theorem residue_eq_zero_iff_of_le (h : v x ≤ 0) :
    v.residue x = 0 ↔ v x < 0 := by
  rw [v.residue_of_le h, IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff]

theorem residue_of_lt (h : v x < 0) : v.residue x = 0 :=
  (v.residue_eq_zero_iff_of_le h.le).2 h

theorem residue_eq_zero_iff : v.residue x = 0 ↔ v x ≠ 0 := by
  rcases le_or_gt (v x) 0 with h | h
  · rw [v.residue_eq_zero_iff_of_le h, lt_iff_le_and_ne, and_iff_right h]
  · exact iff_of_true (v.residue_of_pos h) h.ne'

theorem residue_ne_zero_iff : v.residue x ≠ 0 ↔ v x = 0 :=
  v.residue_eq_zero_iff.not.trans not_not

@[simp] theorem residue_zero : v.residue 0 = 0 := by
  change v.residue (↑(0 : v.ring)) = 0
  rw [v.residue_coe, map_zero]

@[simp] theorem residue_one : v.residue 1 = 1 := by
  change v.residue (↑(1 : v.ring)) = 1
  rw [v.residue_coe, map_one]

theorem residue_add (hx : v x ≤ 0) (hy : v y ≤ 0) :
    v.residue (x + y) = v.residue x + v.residue y := by
  change v.residue (↑((⟨x, hx⟩ : v.ring) + ⟨y, hy⟩)) = _
  rw [v.residue_coe, map_add, v.residue_of_le hx, v.residue_of_le hy]

theorem residue_mul (hx : v x ≤ 0) (hy : v y ≤ 0) :
    v.residue (x * y) = v.residue x * v.residue y := by
  change v.residue (↑((⟨x, hx⟩ : v.ring) * ⟨y, hy⟩)) = _
  rw [v.residue_coe, map_mul, v.residue_of_le hx, v.residue_of_le hy]

@[simp] theorem residue_neg (x : K) :
    v.residue (-x) = -(v.residue x) := by
  rcases le_or_gt (v x) 0 with h | h
  · exact eq_neg_of_add_eq_zero_left (by rw [← v.residue_add (by rwa [v.map_neg]) h,
      neg_add_cancel, v.residue_zero])
  · rw [v.residue_of_pos h, neg_zero]
    exact v.residue_of_pos (by rwa [v.map_neg])

theorem residue_sub (hx : v x ≤ 0) (hy : v y ≤ 0) :
    v.residue (x - y) = v.residue x - v.residue y := by
  rw [sub_eq_add_neg, v.residue_add hx (by rwa [v.map_neg]), v.residue_neg, sub_eq_add_neg]

theorem residue_eq_iff (hx : v x ≤ 0) (hy : v y ≤ 0) :
    v.residue x = v.residue y ↔ v (x - y) < 0 := by
  rw [← sub_eq_zero, ← v.residue_sub hx hy, v.residue_eq_zero_iff_of_le (v.map_sub_le hx hy)]

theorem residue_mul_of_eq_zero_left (hx : v x = 0) :
    v.residue (x * y) = v.residue x * v.residue y := by
  rcases le_or_gt (v y) 0 with hy | hy
  · exact v.residue_mul hx.le hy
  · rw [v.residue_of_pos hy, mul_zero]
    exact v.residue_of_pos (by rwa [v.map_mul, hx, zero_add])

@[simp] theorem residue_inv (x : K) :
    v.residue x⁻¹ = (v.residue x)⁻¹ := by
  by_cases h : v x = 0
  · have hx : x ≠ 0 := fun e ↦ (v.residue_ne_zero_iff.mpr h) (e ▸ v.residue_zero)
    exact eq_inv_of_mul_eq_one_right (by rw [← v.residue_mul_of_eq_zero_left h,
      mul_inv_cancel₀ hx, v.residue_one])
  · have h' : v x⁻¹ ≠ 0 := mt v.toValuation.val_eq_one_iff.mpr h
    rw [v.residue_eq_zero_iff.mpr h, v.residue_eq_zero_iff.mpr h', inv_zero]

theorem residue_div (hy : v y = 0) :
    v.residue (x / y) = v.residue x / v.residue y := by
  have h : v y⁻¹ = 0 := v.toValuation.val_eq_one_iff.mp hy
  rw [div_eq_inv_mul, v.residue_mul_of_eq_zero_left h, v.residue_inv, div_eq_inv_mul]

@[simp] theorem residue_pow (x : K) (n : ℕ) :
    v.residue (x ^ n) = v.residue x ^ n := by
  rcases le_or_gt (v x) 0 with hx | hx
  · change v.residue (↑((⟨x, hx⟩ : v.ring) ^ n)) = _
    rw [v.residue_coe, map_pow, v.residue_of_le hx]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [v.residue_of_pos hx, zero_pow hn]
  exact v.residue_of_pos (by
    change 1 < v.toValuation _
    rw [map_pow]
    exact one_lt_pow₀ hx hn)

@[simp] theorem residue_zpow (x : K) (n : ℤ) :
    v.residue (x ^ n) = v.residue x ^ n := by
  cases n with
  | ofNat k => simp
  | negSucc k => rw [zpow_negSucc, zpow_negSucc, v.residue_inv, v.residue_pow]

variable {ι : Type*} {s : Finset ι} {f : ι → K}

theorem residue_sum (h : ∀ i ∈ s, v (f i) ≤ 0) :
    v.residue (∑ i ∈ s, f i) = ∑ i ∈ s, v.residue (f i) := by
  let g (i : s) : v.ring := ⟨_, h i i.2⟩
  rw [← s.sum_attach (fun i ↦ v.residue (f i)), ← s.sum_attach f]
  change v.residue (∑ i ∈ s.attach, ↑(g i)) = ∑ i ∈ s.attach, v.residue ↑(g i)
  simp only [← AddSubmonoidClass.coe_finsetSum, v.residue_coe, map_sum]

theorem residue_prod (h : ∀ i ∈ s, v (f i) ≤ 0) :
    v.residue (∏ i ∈ s, f i) = ∏ i ∈ s, v.residue (f i) := by
  let g (i : s) : v.ring := ⟨_, h i i.2⟩
  rw [← s.prod_attach (fun i ↦ v.residue (f i)), ← s.prod_attach f]
  change v.residue (∏ i ∈ s.attach, ↑(g i)) = ∏ i ∈ s.attach, v.residue ↑(g i)
  simp only [← SubmonoidClass.coe_finsetProd, v.residue_coe, map_prod]

theorem exists_residue (y : v.Residue) : ∃ x : K, v x ≤ 0 ∧ v.residue x = y := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := v.ring) y
  exact ⟨x, x.2, v.residue_coe _⟩

theorem exists_residue_ne {y : v.Residue} (hy : y ≠ 0) :
    ∃ x : K, v x = 0 ∧ v.residue x = y := by
  obtain ⟨x, _, rfl⟩ := v.exists_residue y
  exact ⟨x, v.residue_ne_zero_iff.mp hy, rfl⟩

theorem residue_surjective : Function.Surjective v.residue := by
  intro y
  obtain ⟨x, _, e⟩ := v.exists_residue y
  exact ⟨x, e⟩

section Algebra

variable (k : Type*) [Field k] [Algebra k K] [v.Trivial k]

/-- The valuation ring viewed as a `k`-subalgebra. -/
def ringSubalgebra : Subalgebra k K :=
  { v.ring.toSubring with algebraMap_mem' := v.trivial_le }

/-- `k`-algebra structure on the valuation ring when `v` is trivial on `k`.
This also gives a `k`-algebra structure on `v.Residue`. -/
instance : Algebra k v.ring :=
  inferInstanceAs (Algebra k (v.ringSubalgebra k))

instance : IsScalarTower k v.ring K := by
  apply IsScalarTower.of_algebraMap_eq
  intro
  rfl

@[simp, norm_cast] theorem coe_algebraMap (x : k) :
    (algebraMap k v.ring x : K) = algebraMap k K x := rfl

@[simp] theorem residue_algebraMap (x : k) :
    v.residue (algebraMap k K x) = algebraMap k v.Residue x :=
  v.residue_coe (algebraMap k v.ring x)

variable {k}

@[simp, norm_cast] theorem coe_smul (c : k) (x : v.ring) :
    (↑(c • x) : K) = c • (x : K) := rfl

theorem residue_smul (c : k) (x : K) :
    v.residue (c • x) = c • v.residue x := by
  rcases eq_or_ne c 0 with rfl | h
  · simp
  · rw [Algebra.smul_def, Algebra.smul_def,
      v.residue_mul_of_eq_zero_left (v.trivial h), v.residue_algebraMap]

variable (k) (k' : Type*) [Field k'] [Algebra k' K] [v.Trivial k'] [Algebra k k']
  [IsScalarTower k k' K]

instance : IsScalarTower k k' v.ring := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  apply Subtype.ext
  simp only [coe_algebraMap]
  exact IsScalarTower.algebraMap_apply k k' K x

end Algebra

@[simp] theorem residue_natCast (n : ℕ) : v.residue n = n := by
  change v.residue (↑(n : v.ring)) = _
  rw [v.residue_coe, map_natCast]

@[simp] theorem residue_intCast (n : ℤ) : v.residue n = n := by
  change v.residue (↑(n : v.ring)) = _
  rw [v.residue_coe, map_intCast]

@[simp] theorem residue_ofNat (n : ℕ) [n.AtLeastTwo] :
    v.residue ofNat(n) = ofNat(n) := v.residue_natCast n

instance (p : ℕ) [CharP K p] : CharP v.ring p := by
  constructor
  intro n
  exact (Subtype.val_injective.eq_iff.symm).trans (CharP.cast_eq_zero_iff K p n)

instance (p : ℕ) [CharP K p] [hp : Fact p.Prime] : CharP v.Residue p := by
  apply (CharP.charP_iff_prime_eq_zero hp.out).2
  rw [← v.residue_natCast, CharP.cast_eq_zero, v.residue_zero]

end OAI.RingTheory.LogValuation

namespace OAI.RingTheory.LogValuation

variable {A K Γ : Type*} [CommRing A] [Field K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  (v : LogValuation K Γ)

/-! ## Universal property -/

/-- The map from the residue field induced by a ring homomorphism from the valuation
ring sending every element of strictly negative value to zero. -/
def residueLift (f : v.ring →+* A) (hf : ∀ x : v.ring, v x < 0 → f x = 0) : v.Residue →+* A :=
  Ideal.Quotient.lift _ f (fun x hx ↦ hf x (v.mem_maximalIdeal_iff.mp hx))

@[simp] theorem residueLift_residue_of_mem (f : v.ring →+* A) (hf) (x : v.ring) :
    v.residueLift f hf (IsLocalRing.residue v.ring x) = f x := rfl

theorem residueLift_residue (f : v.ring →+* A) (hf) {x : K} (hx : v x ≤ 0) :
    v.residueLift f hf (v.residue x) = f ⟨x, hx⟩ := by
  rw [v.residue_of_le hx, v.residueLift_residue_of_mem]

/-! ## Reduction along an integral homomorphism -/

section

/-- Compose a ring homomorphism taking integral values with the residue map. -/
def residueHom (f : A →+* K) (hf : ∀ x, v (f x) ≤ 0) : A →+* v.Residue :=
  (IsLocalRing.residue v.ring).comp (f.codRestrict _ hf)

theorem residueHom_apply (f : A →+* K) (hf) (x : A) :
    v.residueHom f hf x = v.residue (f x) :=
  (v.residue_of_le (hf x)).symm

variable {k : Type*} [Field k] [Algebra k A] [Algebra k K] [v.Trivial k]

/-- Compose an algebra homomorphism taking integral values with the residue map. -/
def residueAlgHom (f : A →ₐ[k] K) (hf : ∀ x, v (f x) ≤ 0) : A →ₐ[k] v.Residue :=
  { v.residueHom f.toRingHom hf with
    commutes' := fun c ↦ (v.residueHom_apply _ _ _).trans (by
      change v.residue (f _) = _
      rw [f.commutes, v.residue_algebraMap]) }

theorem residueAlgHom_apply (f : A →ₐ[k] K) (hf) (x : A) :
    v.residueAlgHom f hf x = v.residue (f x) :=
  v.residueHom_apply _ _ _

end

/-! ## The map on residues -/

variable {L : Type*} [Field L]

section Heterogeneous

variable {Δ : Type*} [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]
  (w : LogValuation L Δ) (f : K →+* L) (hf : ∀ x, w (f x) ≤ 0 ↔ v x ≤ 0)
include hf

private theorem lt_map_iff (x : K) : w (f x) < 0 ↔ v x < 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hL : w (f x) < 0 ↔ 0 < w ((f x)⁻¹) :=
    w.toValuation.val_lt_one_iff ((map_ne_zero f).mpr hx)
  have hK : v x < 0 ↔ 0 < v x⁻¹ := v.toValuation.val_lt_one_iff hx
  rw [hL, hK, ← map_inv₀, ← not_le, hf, not_le]

/-- Induced map of residue fields (version for different value groups). -/
def residueMapOfIntegralIff : v.Residue →+* w.Residue :=
  v.residueLift (w.residueHom (f.comp (algebraMap v.ring K)) (fun x ↦ (hf _).mpr x.2)) (by
    intro x hx
    rw [w.residueHom_apply]
    exact w.residue_of_lt ((lt_map_iff v w f hf _).mpr hx))

theorem residueMapOfIntegralIff_residue (x : K) : v.residueMapOfIntegralIff w f hf (v.residue x) = w.residue (f x) := by
  rcases le_or_gt (v x) 0 with h | h
  · rw [residueMapOfIntegralIff, v.residueLift_residue _ _ h, w.residueHom_apply]; rfl
  · rw [v.residue_of_pos h, map_zero, w.residue_of_pos (not_le.mp ((hf x).not.mpr (not_le.mpr h)))]

end Heterogeneous

variable (w : LogValuation L Γ)

section

variable (f : K →+* L) (hf : ∀ x, w (f x) = v x)
include hf

/-- Induced map of residue fields. -/
def residueMap : v.Residue →+* w.Residue :=
  v.residueMapOfIntegralIff w f (fun x ↦ by rw [hf])

theorem residueMap_residue (x : K) : v.residueMap w f hf (v.residue x) = w.residue (f x) :=
  v.residueMapOfIntegralIff_residue _ _ _ x

theorem residueMap_comp {M : Type*} [Field M] (u : LogValuation M Γ)
    (g : L →+* M) (hg : ∀ y, u (g y) = w y) :
    (w.residueMap u g hg).comp (v.residueMap w f hf) =
      v.residueMap u (g.comp f) (fun x ↦ (hg _).trans (hf x)) := by
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := v.residue_surjective x
  rw [RingHom.comp_apply, v.residueMap_residue, w.residueMap_residue, v.residueMap_residue, RingHom.comp_apply]

theorem surjective_residueMap_of_surjective (h : Function.Surjective f) :
    Function.Surjective (v.residueMap w f hf) := by
  intro y
  obtain ⟨y, rfl⟩ := w.residue_surjective y
  obtain ⟨x, rfl⟩ := h y
  exact ⟨v.residue x, v.residueMap_residue w f hf x⟩

theorem surjective_residueMap_iff :
    Function.Surjective (v.residueMap w f hf) ↔
      ∀ y : L, w y ≤ 0 → ∃ x, w (f x - y) < 0 := by
  constructor
  · intro h y hy
    obtain ⟨x, hx⟩ := h (w.residue y)
    obtain ⟨x, hxv, rfl⟩ := v.exists_residue x
    rw [v.residueMap_residue, w.residue_eq_iff (by rwa [hf]) hy] at hx
    exact ⟨x, hx⟩
  · intro h y
    obtain ⟨y, hy, rfl⟩ := w.exists_residue y
    obtain ⟨x, hx⟩ := h y hy
    refine ⟨v.residue x, ?_⟩
    rw [v.residueMap_residue, w.residue_eq_iff _ hy]
    · exact hx
    · exact sub_add_cancel (f x) y ▸ w.map_add_le hx.le hy

end

theorem residueMap_id :
    v.residueMap v (RingHom.id K) (fun _ ↦ rfl) = RingHom.id v.Residue := by
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := v.residue_surjective x
  exact v.residueMap_residue _ _ _ x

section

variable {k : Type*} [Field k] [Algebra k K] [Algebra k L] [v.Trivial k] [w.Trivial k]

/-- Induced map of residue fields as a `k`-algebra homomorphism. -/
def residueAlgMap (f : K →ₐ[k] L) (hf : ∀ x, w (f x) = v x) :
    v.Residue →ₐ[k] w.Residue :=
  { v.residueMap w f.toRingHom hf with
    commutes' := by
      intro c
      change v.residueMap w f.toRingHom hf (algebraMap _ _ c) = _
      rw [← v.residue_algebraMap, v.residueMap_residue]
      change w.residue (f _) = _
      rw [f.commutes, w.residue_algebraMap] }

theorem residueAlgMap_residue (f : K →ₐ[k] L) (hf) (x : K) :
    v.residueAlgMap w f hf (v.residue x) = w.residue (f x) :=
  v.residueMap_residue w f.toRingHom hf x

end

section

variable [Algebra K L] (h : ∀ x, w (algebraMap K L x) = v x)
include h

/-- Use as `letI := v.residueAlgebra w h`. Not a global instance. -/
abbrev residueAlgebra : Algebra v.Residue w.Residue :=
  (v.residueMap w (algebraMap K L) h).toAlgebra

theorem algebraMap_residue (x : K) :
    letI := v.residueAlgebra w h
    algebraMap v.Residue w.Residue (v.residue x) = w.residue (algebraMap K L x) :=
  v.residueMap_residue w (algebraMap K L) h x

theorem residueAlgebra_algebraMap :
    letI := v.residueAlgebra w h
    algebraMap v.Residue w.Residue = v.residueMap w (algebraMap K L) h :=
  rfl

theorem residueAlgebra_isScalarTower (k : Type*) [Field k] [Algebra k K] [Algebra k L]
    [IsScalarTower k K L] [v.Trivial k] [w.Trivial k] :
    letI := v.residueAlgebra w h
    IsScalarTower k v.Residue w.Residue := by
  let := v.residueAlgebra w h
  apply IsScalarTower.of_algebraMap_eq
  intro c
  rw [← v.residue_algebraMap, v.algebraMap_residue, ← w.residue_algebraMap,
      IsScalarTower.algebraMap_apply k K L c]

theorem residueAlgebra_isScalarTower_residue {M : Type*} [Field M]
    [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    (u : LogValuation M Γ) (h' : ∀ y, u (algebraMap L M y) = w y)
    (h'' : ∀ x, u (algebraMap K M x) = v x) :
    letI := v.residueAlgebra w h
    letI := w.residueAlgebra u h'
    letI := v.residueAlgebra u h''
    IsScalarTower v.Residue w.Residue u.Residue := by
  let := v.residueAlgebra w h
  let := w.residueAlgebra u h'
  let := v.residueAlgebra u h''
  apply IsScalarTower.of_algebraMap_eq
  intro x
  obtain ⟨x, rfl⟩ := v.residue_surjective x
  rw [v.algebraMap_residue, v.algebraMap_residue, w.algebraMap_residue,
      IsScalarTower.algebraMap_apply K L M x]

end

end OAI.RingTheory.LogValuation
