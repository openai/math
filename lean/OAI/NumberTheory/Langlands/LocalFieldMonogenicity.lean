module

public import OAI.NumberTheory.Langlands.TeichmullerRepresentatives
public import OAI.NumberTheory.Langlands.RamificationIndices
public import Mathlib.RingTheory.PowerBasis
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Topology.Algebra.Module.Compact
import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity

/-!
# Monogenicity of local field integers

An integral element of L generates over the integers of K if and
only if its residue generates and (if ramified) its distance to
its Teichmüller part is maximal among distances less than one.
We give the sufficient direction. Thus a Teichmüller lift of
a residue generator plus an arbitrary uniformizer always works,
and in the unramified case the residue condition suffices.

Proof: every integer subalgebra is compact. By nearest points, it
therefore contains the Teichmüller lifts of all its residues. Also
by nearest points, if it has all residues and contains a uniformizer
then it is full (expand in digits).
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open IsLocalRing Algebra

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]

namespace integers

variable {K L} (A : Subalgebra (integers K) (integers L))

lemma isCompact_subalgebra : IsCompact (A : Set (integers L)) := by
  let := toNormedAlgebra K L
  have : ContinuousSMul (integers K) (integers L) :=
    ⟨continuous_induced_rng.mpr <|
      (continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd)⟩
  exact Submodule.isCompact_of_fg (IsNoetherian.noetherian A.toSubmodule)

lemma teich_mem {x : integers L} (hx : x ∈ A) :
    teich L (residue _ x) ∈ A := by
  let y := teich L (residue _ x)
  obtain ⟨z, hz, hm⟩ := (isCompact_subalgebra A).exists_isMinOn ⟨x, hx⟩
    (continuous_id.dist (continuous_const (y := y))).continuousOn
  change ∀ ⦃w⦄, w ∈ A → dist z y ≤ dist w y at hm
  have hxy : residue _ x = residue _ y := (residue_teich _).symm
  have hy : y ^ resCard L = y := by unfold y; rw [← map_pow, pow_resCard]
  have hzy : residue _ z = residue _ y :=
    residue_eq.mpr (lt_of_le_of_lt (hm hx) (residue_eq.mp hxy))
  by_cases he : z = y
  · subst z; exact hz
  · have h := pow_closer (cast_resCard L) hzy he
    rw [hy] at h
    exact (h.not_ge (hm (A.pow_mem hz _))).elim

lemma full (hr : ∀ a : resField L, ∃ x ∈ A, residue _ x = a)
    (π : integers L) (hπ : IsUnif (π : L)) (hm : π ∈ A) :
    A = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y, hy, hn⟩ := (isCompact_subalgebra A).exists_isMinOn ⟨0, A.zero_mem⟩
    ((continuous_const (y := x)).sub continuous_id).norm.continuousOn
  by_contra hx
  have hne : x - y ≠ 0 := sub_ne_zero.mpr (by rintro rfl; contradiction)
  obtain ⟨n, u, e⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne (isUnif_iff.mp hπ)
  obtain ⟨z, hz, h⟩ := hr (residue _ u)
  have hs : ‖(u : integers L) - z‖ < ‖(u : integers L)‖ := by
    rw [← dist_eq_norm_sub, show ‖(u : integers L)‖ = 1 from isUnit_iff.mp u.isUnit]
    exact residue_eq.mp h.symm
  have hu : 0 < ‖π^n‖ :=
    norm_pos_iff.mpr <| pow_ne_zero n (isUnif_iff.mp hπ).ne_zero
  have : ‖x - (y + z * π^n)‖ < ‖x - y‖ := by
    rw [← sub_sub, e, ← sub_mul, norm_mul, norm_mul]
    exact mul_lt_mul_of_pos_right hs hu
  exact this.not_ge (hn <| A.add_mem hy (A.mul_mem hz (A.pow_mem hm n)))

omit [LocalFld K] [LocalFld L] in
lemma hasResidues {x : integers L} (hx : x ∈ A)
    (hg : adjoin (resField K) {residue _ x} = ⊤) (a : resField L) :
    ∃ y ∈ A, residue _ y = a := by
  have ha : a ∈ adjoin (resField K) {residue _ x} := by rw [hg]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact ⟨x, hx, (Set.mem_singleton_iff.mp ha).symm⟩
  | algebraMap r =>
    obtain ⟨z, rfl⟩ := residue_surjective r
    exact ⟨_, A.algebraMap_mem z, (ResidueField.algebraMap_residue _).symm⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨b, hb, rfl⟩ := ih₁; obtain ⟨c, hc, rfl⟩ := ih₂
    exact ⟨_, A.add_mem hb hc, map_add _ _ _⟩
  | mul _ _ _ _ ih₁ ih₂ =>
    obtain ⟨b, hb, rfl⟩ := ih₁; obtain ⟨c, hc, rfl⟩ := ih₂
    exact ⟨_, A.mul_mem hb hc, map_mul _ _ _⟩

end integers

variable {L}

/-- Single generator of the integers. -/
@[expose] def IntegralGen (x : integers L) : Prop :=
  adjoin (integers K) {x} = ⊤

namespace IntegralGen

variable {K} {x : integers L}

/-- The integral power basis. -/
def powerBasis (h : IntegralGen K x) : PowerBasis (integers K) (integers L) :=
  PowerBasis.ofAdjoinEqTop' (IsIntegral.of_finite _ _) h

@[simp] lemma powerBasis_gen (h : IntegralGen K x) : h.powerBasis.gen = x :=
  PowerBasis.ofAdjoinEqTop'_gen _ _

omit [LocalFld K] [LocalFld L] in
lemma exists_polynomial (h : IntegralGen K x) (y : integers L) :
    ∃ P : Polynomial (integers K), Polynomial.aeval x P = y := by
  change y ∈ (Polynomial.aeval (R := integers K) x).range
  unfold IntegralGen at h
  rw [← adjoin_singleton_eq_range_aeval, h]
  trivial

omit [LocalFld K] [LocalFld L] in
lemma tower (h : IntegralGen K x)
    (E : Type) [NontriviallyNormedField E] [IsUltrametricDist E]
    [Algebra K E] [NormSMulClass K E] [Algebra E L] [NormSMulClass E L] [IsScalarTower K E L] :
    IntegralGen E x := by
  have le : adjoin (integers K) {x} ≤
      (adjoin (integers E) {x}).restrictScalars (integers K) :=
    adjoin_le (show _ ⊆ (adjoin (integers E) {x} : Set (integers L)) from subset_adjoin)
  unfold IntegralGen at h
  rw [h] at le
  exact top_unique fun _ _ => le trivial

lemma mk (hr : adjoin (resField K) {residue _ x} = ⊤)
    (hu : IsUnif ((x : L) - teich L (residue _ x))) :
    IntegralGen K x := by
  let A := adjoin (integers K) {x}
  have hx : x ∈ A := subset_adjoin (Set.mem_singleton _)
  exact integers.full A (integers.hasResidues A hx hr) (x - teich L (residue _ x)) hu
    (A.sub_mem hx (integers.teich_mem A hx))

lemma unram (h : ramIndex K L = 1) (hr : adjoin (resField K) {residue _ x} = ⊤) :
    IntegralGen K x := by
  let A := adjoin (integers K) {x}
  have hx : x ∈ A := subset_adjoin (Set.mem_singleton _)
  refine integers.full A (integers.hasResidues A hx hr) _ ?_ (A.algebraMap_mem (uniformizerInt K))
  rw [integers.coe_algebraMap, coe_uniformizerInt, IsUnif,
    ord_algebraMap_uniformizer, h, Nat.cast_one]

lemma teich_add {a : resField L} (ha : adjoin (resField K) {a} = ⊤)
    {π : integers L} (hπ : IsUnif (π : L)) :
    IntegralGen K (teich L a + π) := by
  have hr : residue _ π = 0 :=
    (residue_eq_zero_iff _).mpr (integers.mem_maximalIdeal.mpr hπ.norm_lt_one)
  have e : residue _ (teich L a + π) = a := by rw [map_add, hr, add_zero, residue_teich]
  apply mk
  · rwa [e]
  · rw [e]; exact (add_sub_cancel_left (teich L a : L) π).symm ▸ hπ

lemma total (h : resDegree K L = 1) {π : integers L} (hπ : IsUnif (π : L)) :
    IntegralGen K π := by
  rw [resDegree_eq_finrank, Algebra.finrank_eq_one_iff_bijective_algebraMap] at h
  have he : adjoin (resField K) {(0 : resField L)} = ⊤ := by
    apply top_unique; intro x _
    obtain ⟨a, rfl⟩ := h.surjective x
    exact Subalgebra.algebraMap_mem _ _
  simpa only [map_zero, zero_add] using teich_add he hπ

end IntegralGen

variable (L)

lemma exists_resField_gen : ∃ a : resField L, adjoin (resField K) {a} = ⊤ :=
  let b := Field.powerBasisOfFiniteOfSeparable (resField K) (resField L)
  ⟨_, b.adjoin_gen_eq_top⟩

theorem exists_integralGen : ∃ x : integers L, IntegralGen K x := by
  obtain ⟨a, ha⟩ := exists_resField_gen K L
  exact ⟨teich L a + uniformizerInt L, IntegralGen.teich_add ha (isUnif_uniformizer _)⟩

end OAI.NumberTheory.Langlands
