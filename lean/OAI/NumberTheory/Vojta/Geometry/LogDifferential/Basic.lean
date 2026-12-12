module

public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Logarithmic differentials over a valued field

Definitions and statement of the isometry and residue lemmas. Used to
control loss in local Jacobian inequalities when passing between fields
in the proof of Theorem A.

All valuations here may have arbitrary rank and value group; we only need
that they are trivial on the ground field of characteristic zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]

/-- Logarithmic differential, extended by zero at zero. -/
def dlog (x : K) : Ω[K⁄k] := x⁻¹ • KaehlerDifferential.D k K x

/-- Lattice of logarithmic differentials (no finite generation implied). -/
def logLattice (O : ValuationSubring K) : Submodule O Ω[K⁄k] :=
  Submodule.span O (Set.range (dlog k))

lemma dlog_mem (O : ValuationSubring K) (x : K) : dlog k x ∈ logLattice k O :=
  Submodule.subset_span ⟨_, rfl⟩

@[simp] lemma dlog_zero : dlog k (0 : K) = 0 := by simp [dlog]
@[simp] lemma dlog_one : dlog k (1 : K) = 0 := by simp [dlog]

lemma self_smul_dlog (x : K) : x • dlog k x = KaehlerDifferential.D k K x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [dlog, smul_smul, mul_inv_cancel₀ hx, one_smul]

lemma dlog_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    dlog k (x * y) = dlog k x + dlog k y := by
  rw [add_comm]
  unfold dlog
  rw [Derivation.leibniz, smul_add, smul_smul, smul_smul]
  rw [show (x * y)⁻¹ * x = y⁻¹ by rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hx, mul_one]]
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ hy, mul_one]

lemma dlog_inv (x : K) : dlog k x⁻¹ = - dlog k x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [eq_neg_iff_add_eq_zero, ← dlog_mul _ (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, dlog_one]

lemma dlog_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    dlog k (x / y) = dlog k x - dlog k y := by
  rw [div_eq_mul_inv, dlog_mul _ hx (inv_ne_zero hy), dlog_inv, sub_eq_add_neg]

lemma map_dlog (L : Type*) [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    (x : K) :
    KaehlerDifferential.map k k K L (dlog k x) = dlog k (algebraMap K L x) := by
  unfold dlog
  rw [map_smul, KaehlerDifferential.map_D, ← map_inv₀, IsScalarTower.algebraMap_smul]

lemma span_dlog : Submodule.span K (Set.range (dlog k (K := K))) = ⊤ := by
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  rw [← self_smul_dlog]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/--
Two basic lemmas on the log lattice: isometry on passing to a subfield,
and valuative residues. The valuation is assumed trivial on the
characteristic-zero base field.
-/
structure DlogIsometry : Prop where
  /-- If an integral log differential comes from a subfield (up to
  extension of scalars), then it is an integral combination of dlogs of
  elements of the subfield. -/
  restrict (k E : Type) {K : Type} [Field k] [CharZero k] [Field E] [Field K]
    [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O)
    (ω : Ω[K⁄k]) (h : ω ∈ logLattice k O)
    (h' : ω ∈ Submodule.span K (Set.range (fun x => dlog k (algebraMap E K x)))) :
    ω ∈ Submodule.span O (Set.range (fun x => dlog k (algebraMap E K x)))

  /-- For an additive map out of the value group into any residue extension,
  applying this map is consistent with all integral dlog relations. -/
  residue (k : Type) {K κ : Type} [Field k] [CharZero k] [Field K] [Field κ]
    [Algebra k K] (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O)
    (red : O →+* κ) [IsLocalHom red]
    (ord : K → κ)
    (hz : ∀ x, x ∈ O → x⁻¹ ∈ O → ord x = 0)
    (hm : ∀ x y : K, x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y)
    {ι : Type} (s : Finset ι) (a : ι → O) (x : ι → K)
    (h : ∑ i ∈ s, a i • dlog k (x i) = 0) :
    ∑ i ∈ s, red (a i) * ord (x i) = 0

end OAI.NumberTheory.Vojta.Geometry
