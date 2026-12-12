module

public import OAI.NumberTheory.Transcendence.PeriodBounds.EtalePackets.Packets
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GenericDegree
import OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles.GenericRank

/-!
# Residue degree and module rank

Compute on affines. Also apply to the setup of Prescribed.

Part of EtalePackets (sheet backing; *Arithmetic estimates* §§2,4; *p-adic Schanuel* §6). This adapts earlier OpenAI proofs using Lean and Mathlib.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.EtalePackets

open AlgebraicGeometry CategoryTheory
open scoped nonZeroDivisors

section Fields
variable (R S K L : Type) [CommRing R] [CommRing S] [IsDomain R]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L]
    [Algebra R S] [Algebra K L]

open Module in
lemma fraction_degree
    (h : (algebraMap K L).comp (algebraMap R K) = (algebraMap S L).comp (algebraMap R S)) :
    finrank K L = finrank R S := by
  let := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K L := .of_algebraMap_eq' rfl
  have : IsScalarTower R S L := .of_algebraMap_eq' h
  have hi : Function.Injective (algebraMap R S) :=
    Function.Injective.of_comp (f := algebraMap S L)
      (by rw [← RingHom.coe_comp, ← h]
          exact (algebraMap K L).injective.comp (IsFractionRing.injective R K))
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective ..).mpr hi
  by_cases hp : 0 < finrank R S
  · have := ReturnBounds.algebraic_finrank_pos hp
    exact IsFractionRing.finrank_eq ..
  have hle : Module.rank R S ≤ Module.rank K L := by
    rw [IsLocalization.rank_eq K R⁰ le_rfl]
    exact (IsScalarTower.toAlgHom R S L).toLinearMap.rank_le_of_injective (IsFractionRing.injective S L)
  have hl : ¬0 < finrank K L := by
    intro hl
    apply hp
    refine Cardinal.toNat_pos.mpr ⟨?_, hle.trans_lt (Cardinal.toNat_pos.mp hl).2⟩
    exact ne_of_gt (lt_of_lt_of_le (by simp)
      ((Algebra.linearMap R S).rank_le_of_injective hi))
  omega

end Fields

variable {R S : Type} [CommRing R] [CommRing S]

def addr (x : Sp R) : R →+* (Sp R).residueField x :=
  Sp.pre ((Sp R).fromSpecResidueField x)

lemma addr_map (x : Sp R) : Sp.map (addr x) = (Sp R).fromSpecResidueField x :=
  Sp.map_pre _

local instance (x : Sp R) : x.asIdeal.IsPrime := x.isPrime

lemma frac [IsDomain R] (x : Sp R) (hx : x = genericPoint (Sp R)) :
    letI := (addr x).toAlgebra
    IsFractionRing R ((Sp R).residueField x) := by
  let := (addr x).toAlgebra
  have : IsFractionRing R x.asIdeal.ResidueField := by
    rw [hx, genericPoint_eq_bot_of_affine]
    exact inferInstanceAs (IsFractionRing R (⊥ : Ideal R).ResidueField)
  let i := Scheme.Spec.residueFieldIso (.of R) x
  have he : i.inv.hom.comp (algebraMap R x.asIdeal.ResidueField) =
      addr x := by
    apply (Function.LeftInverse.injective Sp.pre_map)
    rw [Sp.map_comp, addr_map]
    exact Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField _ _
  exact IsFractionRing.of_algEquiv (AlgEquiv.ofRingEquiv (R := R)
    (A₁ := x.asIdeal.ResidueField) (A₂ := (Sp R).residueField x) (f := i.symm.commRingCatIsoToRingEquiv)
    (DFunLike.congr_fun he))

public lemma atTip {X Y : Scheme.{0}} [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Y) [IsDominant f] :
    f (genericPoint X) = genericPoint Y := by
  -- As generic_image in BallAverages.GoodModel
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, f.denseRange.closure_range] at h
  exact h.eq (genericPoint_spec _)

variable [IsDomain R] [IsDomain S]

public lemma deg (u : R →+* S) [IsDominant (Sp.map u)] :
    (Sp.map u).residueDegree (genericPoint (Sp S)) =
      letI := u.toAlgebra; Module.finrank R S := by
  let f := Sp.map u
  let x := genericPoint (Sp S)
  let := u.toAlgebra
  let := (addr (f x)).toAlgebra
  let := (addr x).toAlgebra
  let := (f.residueFieldMap x).hom.toAlgebra
  have h1 := frac x rfl
  have h2 := frac (f x) (atTip f)
  apply fraction_degree R S ((Sp R).residueField (f x)) ((Sp S).residueField x)
  change (f.residueFieldMap x).hom.comp (addr (f x)) = (addr x).comp u
  apply (Function.LeftInverse.injective Sp.pre_map)
  rw [Sp.map_comp, Sp.map_comp, addr_map, addr_map]
  exact f.SpecMap_residueFieldMap_fromSpecResidueField x

open MvPolynomial

public theorem planeSpan : PlaneSpan := by
  intro σ E _ _ N _ T _ _ _ _ c hc
  let u := (aeval (R := E) c).toRingHom
  have wf : (Sp.map u ≫ N.inc) ≫ N.proj = Sp.map (algebraMap E T) := by
    rw [Category.assoc, N.comm, ← Sp.map_comp]
    congr 1
    ext; simp [u]
  have : IsDominant (Sp.map u) := by
    -- cf. Geo.Deligne.Density.dominant_sp_map
    constructor
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical u).mpr
    rw [(RingHom.injective_iff_ker_eq_bot u).mp (ReturnBounds.injective_sheetDegree hc)]
    exact bot_le
  have : IsDominant N.inc :=
    ⟨N.inc.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  change _ ∧ Smooth ((Sp.map u ≫ N.inc) ≫ N.proj) ∧ IsDominant (Sp.map u ≫ N.inc) ∧ _
  refine ⟨inferInstance, ?_, inferInstance, ?_, wf, ?_⟩
  · rw [wf]
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  · rw [Scheme.Hom.residueDegree_comp, N.inc.residueDegree_of_preimmersion, one_mul]
    exact deg u
  · intro F _ _ φ
    rw [Scheme.pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt, Nest.mkPt]
    congr 2
    ext <;> simp

end OAI.NumberTheory.Transcendence.PeriodBounds.EtalePackets
