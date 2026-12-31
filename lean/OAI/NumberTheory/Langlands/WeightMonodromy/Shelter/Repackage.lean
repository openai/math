module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Shelter.VarietiesStatement
public import OAI.NumberTheory.Langlands.WeightMonodromy.VarietiesStatement
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Reliable
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Foundation
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.SinglePlaceGlobalization
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.LocalFieldFinite
import OAI.NumberTheory.Langlands.LocalWeil.FrobTest
import OAI.NumberTheory.Langlands.RootsBase
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

/-!
# Repackage WeightForVarieties in a reliable library

We use auxiliary number field places for the library's local fields;
they suffice by globalization. Base change the variety along the auxiliary
isomorphism of fields, and use WeightForVarieties there.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Shelter

open Charter AlgebraicGeometry.Langlands.EtaleTheory AG Space
open _root_.CategoryTheory
open scoped TensorProduct

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]

lemma camp_weil {p : ℕ} [Fact p.Prime] (v : FinPlace F)
    (f : ℚ_[p] →+* v.Comp) (hf : Isometry f) : Weil p (camp v) where
  prime := by
    have h : resChar v.Comp = ⟨p, Fact.out⟩ := by
      erw [resChar_eq_iff, ← map_natCast f, hf.norm_map_of_map_zero (map_zero _)]
      exact Padic.norm_p_lt_one
    rw [← v.resChar_comp, h]
  residue := v.resCard_comp.symm
  size := v.one_lt_q
  injective := LocalWeil.injective_toGalois v.Comp
  add := WeilDegree.deg_mul
  surjective := WeilDegree.deg_surjective
  degree g d := by
    refine ((LocalWeil.pair_test v.Comp).2.2 g d).trans ?_
    simp [FrobTest, v.resCard_comp]

section

variable {k W : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W] [WeilDegree W]

theorem grade_root (D : WD k W) (g : W) (j : ℤ) (a : k) (x : D)
    (hx : x ∈ D.fil j) (hn : x ∉ D.fil (j-1))
    (he : D.r.ρ g x - a • x ∈ D.fil (j-1)) :
    a ∈ (D.gr j).roots g := by
  rw [FRep.roots, FRep.charpoly, Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  let π := D.r.mkSubquot (D.filSub j) (D.filSub (j-1))
  let x₀ : D.r.sub (D.filSub j) := ⟨x, hx⟩
  refine (Submodule.ne_bot_iff _).mpr ⟨π x₀, Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · apply sub_eq_zero.mp
    change π ((D.r.sub (D.filSub j)).ρ g x₀) - a • π x₀ = 0
    rw [← map_smul, ← map_sub]
    exact (D.r.mkSubquot_eq_zero ..).mpr he
  · exact fun h => hn ((D.r.mkSubquot_eq_zero ..).mp h)

end

lemma weight {ℓ : ℕ} [Fact ℓ.Prime] (v : FinPlace F) (D : WD (QpBar ℓ) (LocalWeil v.Comp))
    {i} (h : CohomWeight i D) : Weight (camp v) (Charter.forget D) i where
  nilpotent := D.nilpotent
  relation w x := DFunLike.congr_fun ((Charter.valid v D).relation w) x
  kernel := by
    obtain ⟨_, hV, hv⟩ := (Charter.valid v D).smooth
    obtain ⟨U, hs, hu, h1⟩ := mem_nhds_iff.mp hV
    exact ⟨U, hu, h1, fun w hw he x => DFunLike.congr_fun (hv w hw (hs he)) x⟩
  monodromy := ⟨D.fil, Jordan.fil_isMonodromyFiltration D.nilpotent, fun _ h => h.eq_fil⟩
  stable M hM w j := by rw [hM.eq_fil]; exact fun _ => D.act_mem_fil w
  eigenvalue M hM w hw j a := by
    rw [hM.eq_fil]
    intro x hx hn he
    have ha := grade_root D w j a x hx hn he
    have h' := h w hw j a ha
    rw [v.resCard_comp] at h'
    exact ⟨fun he => FRep.zero_notMem_roots _ _ (he ▸ ha), h'.1.1, h'.1.2, h'.2⟩

section

variable [C : Cohomology] [FiniteDimensionality]
variable {K L : Type} [Field K] [Field L] [CharZero L] (e : K ≃+* L)
variable {X : Space ℤ} {f : X ⟶ spec K} (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ)

attribute [local instance] FiniteDimensionality.finite

lemma realizes (Z : Var L) {a : Z.obj.left ⟶ X}
    (h : IsPullback a Z.obj.hom f (sp e)) :
    Realizes C e f i (Z.rep ℓ i) := by
  let Y := Z.fiber (AlgClosure L)
  let t := Cohomology.iso ℓ i Y
  let b : (QpBar ℓ ⊗[ℚ_[ℓ]] Cohomology.space ℓ i Y) ≃ₗ[QpBar ℓ] Z.rep ℓ i :=
    t.symm.baseChange _ _ _ _
  let j := (Z.realization ℓ i (AlgClosure L)).toBaseChange (QpBar ℓ)
  have hb x : b (1 ⊗ₜ x) = j (t.symm x) := LinearEquiv.baseChange_tmul ..
  refine ⟨Y, _, _, (pb.isPullback ..).paste_horiz h, inferInstance, b, ?_⟩
  refine fun g => ⟨Z.galMap g, rfl, rfl, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := t.surjective x
  rw [← Cohomology.iso_pull ℓ i (Z.galMap g), hb, hb, t.symm_apply_apply, t.symm_apply_apply]
  exact ((Z.realization ℓ i (AlgClosure L)).ρ_toBaseChange _ g x).symm

lemma exists_realizes (hs : Smooth f) (hp : Proper f) :
    ∃ Z : Var L, Realizes C e f i (Z.rep ℓ i) :=
  let u : spec L ⟶ spec K := sp e
  let Z : Var L := {
    obj := Over.mk (pb.snd f u)
    smooth := ⟨Relative.pb_snd hs.representable _, hs.charts.pb_snd _⟩
    proper := hp.base (pb.isPullback f u) }
  ⟨Z, realizes e ℓ i Z (pb.isPullback f u)⟩

end

public theorem repackage [C : Cohomology] [FiniteDimensionality]
    [PeriodRings] [LocalWDData]
    (etale : Textbook C)
    (world : ∀ ℓ, [Fact (Nat.Prime ℓ)] → Reliable (library ℓ))
    (varieties : WeightForVarieties) :
    Statement := by
  choose b standard sound using fun (ℓ) [Fact (Nat.Prime ℓ)] => (world ℓ).2
  refine ⟨fun L _ _ _ => ⟨inferInstance, isometry_algebraMap L _⟩, C, b, etale, standard, ?_⟩
  intro p _ K _ _ _
  let := spectralNorm.nontriviallyNormedField ℚ_[p] K
  let := spectralNorm.normedAlgebra ℚ_[p] K
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have : LocalFld K := .of_finiteDimensional ℚ_[p] K
  obtain ⟨L, _, _, v, e, he⟩ := exists_global_fin K
  have h := (he.right_inv e.apply_symm_apply).comp (isometry_algebraMap ℚ_[p] K)
  refine ⟨L, _, inferInstance, v, camp v, e.symm, h,
    camp_weil v (e.symm.toRingHom.comp (algebraMap ..)) h, ?_⟩
  intro ℓ _
  refine ⟨vista ℓ v, (sound ℓ L).2 v, ?_⟩
  intro X f hs hp i
  obtain ⟨Z, hZ⟩ := exists_realizes e.symm ℓ i hs hp
  obtain ⟨hg, hw⟩ := varieties.weight Z ℓ i
  exact ⟨_, hZ, hg, weight v _ hw⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Shelter
