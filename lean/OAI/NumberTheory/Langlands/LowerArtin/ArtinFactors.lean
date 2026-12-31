module

public import OAI.NumberTheory.Langlands.ArtinLower
public import OAI.NumberTheory.Langlands.LocalReciprocity.Reciprocity
import OAI.NumberTheory.Langlands.LocalWeil.LocalWeilSubgroup
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.FRep.NoSmall
import OAI.NumberTheory.Langlands.LocalWeil.Dense
import OAI.NumberTheory.Langlands.LocalFieldFinite
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Existence of the finite level

After removing an unramified twist. In particular the lower formula
of `ArtinLower` applies.
-/

@[expose] public section

noncomputable section

open Topology

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LowerArtin

open LocalWeil WeilDegree

section

variable {K L : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    [Algebra K L] [NormSMulClass K L] [IsGalois K L]

/-- Factorization through a finite Galois group after removing the
unramified twist with Frobenius value `a`. Like `Param`, phrased on
characters. -/
def Factors (j : L →ₐ[K] AlgClosure K) (P : Param (LocalWeil K))
    (a : ℂˣ) (Q : Param Gal(L/K)) : Prop :=
  ∀ w, P.char w = Q.char (AbsGal.res j (toGalois K w)) * (a ^ deg w : ℂˣ)

omit [LocalFld L] [IsUltrametricDist L] [NormSMulClass K L] in
lemma Factors.tracks {j : L →ₐ[K] AlgClosure K} {P : Param (LocalWeil K)}
    {a : ℂˣ} {Q : Param Gal(L/K)} (h : Factors j P a Q) : Tracks j P Q := by
  rintro w (hw : deg w = 0)
  simpa [hw] using h w

end

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

def HasFactor (P : Param (LocalWeil K)) (a : ℂˣ) : Prop :=
  ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : LocalFld L) (_ : IsUltrametricDist L)
    (_ : Algebra K L) (_ : NormSMulClass K L) (_ : IsGalois K L)
    (j : L →ₐ[K] AlgClosure K) (Q : Param Gal(L/K)), Factors j P a Q

private lemma hasFactor (P : Param (LocalWeil K)) (a : ℂˣ) (R : Param (LocalWeil K))
    (he : ∀ w, P.char w = R.char w * (a ^ deg w : ℂˣ))
    (U : Subgroup (AbsGal K)) (hu : IsOpen (U : Set (AbsGal K)))
    (ht : ∀ w, toGalois K w ∈ U → R.char w = R.dim) : HasFactor P a := by
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hu U.one_mem
  let E := IntermediateField.fixedField N.toSubgroup
  have hfix : E.fixingSubgroup = N :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, N.isClosed⟩
  have : FiniteDimensional K E := by rw [← InfiniteGalois.isOpen_iff_finite, hfix]; exact N.isOpen
  have : IsGalois K E := by rw [← InfiniteGalois.normal_iff_isGalois, hfix]; infer_instance
  let f := (AbsGal.res E.val).comp (toGalois K)
  have hd : DenseRange f :=
    (AbsGal.res_surjective E.val).denseRange.comp (denseRange_toGalois K)
      (AbsGal.res E.val).continuous
  have hq : IsQuotientMap f :=
    (show IsClosedMap f from fun _ _ ↦ isClosed_discrete _).isQuotientMap f.continuous
      (fun x ↦ (isClosed_discrete (Set.range f)).closure_subset (hd x))
  have hker : R.TrivialOn f.ker := by
    refine (R.trivialOn_iff_char _).mpr ?_
    intro w hw
    refine ht w (hN ?_)
    change toGalois K w ∈ N.toSubgroup
    rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
    change AbsGal.res E.val (toGalois K w) = 1 at hw
    intro x hx
    simpa [hw] using (AbsGal.map_res E.val (toGalois K w) ⟨x,hx⟩).symm
  refine ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,E.val,R.desc f hq hker,?_⟩
  intro w
  change _ = ((R.desc f hq hker).comp f).char w * _
  rw [Param.comp_desc]
  exact he w

variable [LocalReciprocity]

open LocalReciprocity

private lemma kill (ψ : LocalChar K) (hψ : ψ (uniformizer K) = 1) :
    ∃ U : Subgroup (AbsGal K), IsOpen (U : Set (AbsGal K)) ∧
      ∀ w, toGalois K w ∈ U → ψ (classArith K w) = 1 := by
  let S := (ψ.comp (classArith K)).ker
  have ho : IsOpen (S : Set (LocalWeil K)) := ψ.isOpen_ker.preimage (classArith K).continuous
  obtain ⟨x,hx⟩ := surjective_classArith K (uniformizer K)
  have hd : deg x = 1 := by rw [deg_eq, ← ordHom_classArith,hx]; simp [ordHom_apply]
  have hm : x ∈ S := by change ψ (classArith K x) = 1; rw [hx,hψ]
  have := QuotientGroup.discreteTopology_iff.mpr ho
  let f : inertia (LocalWeil K) → (LocalWeil K ⧸ S) := fun u ↦ (u.val : LocalWeil K)
  have hc : Continuous f := QuotientGroup.continuous_mk.comp continuous_subtype_val
  have hs : Function.Surjective f := by
    rintro ⟨w⟩
    refine ⟨⟨w * x ^ (-deg w),by simp [hd]⟩, QuotientGroup.eq.mpr ?_⟩
    simpa using S.inv_mem (S.zpow_mem hm (-deg w))
  have := hs.compactSpace hc
  have : Finite (LocalWeil K ⧸ S) := finite_of_compact_of_discrete
  have : S.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨U,hU⟩ := exists_comap_toGalois S ho
  exact ⟨U,U.isOpen, fun w hw ↦ show w ∈ S from by rwa [← hU]⟩

lemma twist_factor (P : Param (AbsGal K)) (χ : LocalChar K) :
    HasFactor (P.comp (toGalois K) * χ.toParam.dual) (χ (uniformizer K)) := by
  let a := χ (uniformizer K)
  let ψ : LocalChar K := χ / LocalChar.unram K a
  have ψ_eq x : ψ x = χ x / LocalChar.unram K a x := rfl
  obtain ⟨U,hU,hψ⟩ := kill ψ (by simp [ψ_eq,a])
  have e (ξ : LocalChar K) (w) :
      (P.comp (toGalois K) * ξ.toParam.dual).char w =
        P.char (toGalois K w) * ξ (classArith K w) := by
    simp [classGeom_apply,-LocalChar.dual_toParam]
  let S := P.rep.ρ.ker
  refine hasFactor _ a (P.comp (toGalois K) * ψ.toParam.dual) ?_ (S ⊓ U)
    (P.isContinuous_rep.openKer.inter hU) ?_
  · intro w
    have ha : LocalChar.unram K a (classArith K w) = a ^ deg w := by
      rw [LocalChar.unram_apply,deg_eq, ← ordHom_classArith,ordHom_apply]
      rfl
    rw [e,e,mul_assoc, ← Units.val_mul]
    rw [ψ_eq,ha,div_mul_cancel]
  · intro w hw
    have h : P.TrivialOn S := le_rfl
    rw [e,hψ _ hw.2,h.char hw.1]; simp

lemma local_factor {F : Type} [Field F] [NumberField F]
    (P : Param (AbsGal F)) (χ : HeckeChar F) (v : FinPlace F) :
    HasFactor (artinLocal P χ v.toPlace) (χ.localComponent v.toPlace (uniformizer v.Comp)) := by
  rw [artinLocal, ← Param.comp_comp]
  exact twist_factor ..

end OAI.NumberTheory.Langlands.LowerArtin
