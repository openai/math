module

public import OAI.NumberTheory.Langlands.Proper

/-!
# Local parameters: genuine case interfaces
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open _root_.Topology _root_.NumberField

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] [FullLocal K]

/-- Additional property: each extended Weil group is the actual Weil group.
Together with the surjectivity of the basic laws; not assumed generally. -/
class GenuineWeil : Prop where
  proj_injective {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {v : FinPlace F} (P : Prolong K ι v) : Function.Injective P.proj

/-- Also, the maps from extended-Weil × SU(2) are injective.
This is a much later target (Paper 6); not asserted for basic constructions. -/
class GenuineLocal : Prop extends GenuineWeil K where
  locFin_injective {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {v : FinPlace F} (P : Prolong K ι v) : Function.Injective P.locFin

namespace Prolong

variable {K} {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : FinPlace F} (P : Prolong K ι v)

lemma proj_injective [GenuineWeil K] : Function.Injective P.proj :=
  GenuineWeil.proj_injective P

lemma locFin_injective [GenuineLocal K] : Function.Injective P.locFin :=
  GenuineLocal.locFin_injective P

variable [FullLocalBasic K]

section
variable [GenuineWeil K]

/-- Identification with the ordinary Weil group (in the genuine case). -/
def projEquiv : P.W ≃ₜ* LocalWeil v.Comp :=
  let hq := P.proj_isProperMap.isClosedMap.isQuotientMap
    (map_continuous P.proj) P.proj_surjective
  (MulEquiv.ofBijective P.proj ⟨P.proj_injective, P.proj_surjective⟩).toContinuousMulEquiv
    fun _ => hq.isCoinducing.isOpen_preimage

lemma projEquiv_apply (w) : P.projEquiv w = P.proj w := rfl
lemma proj_projEquiv_symm (w) : P.proj (P.projEquiv.symm w) = w :=
  P.projEquiv.apply_symm_apply w
lemma projEquiv_symm_proj (w) : P.projEquiv.symm (P.proj w) = w :=
  P.projEquiv.symm_apply_apply w

/-- The finite local map with the honest local Weil group. -/
def genuineLocFin : LocalWeil v.Comp × SU2 →ₜ* ZF K ι :=
  P.locFin.comp (ContinuousMonoidHom.prodMap P.projEquiv.symm (.id _))

lemma genuineLocFin_apply (x) :
    P.genuineLocFin x = P.locFin (P.projEquiv.symm x.1, x.2) := rfl

lemma genuineLocFin_proj (w) (u) :
    P.genuineLocFin (P.proj w, u) = P.locFin (w, u) := by
  rw [genuineLocFin_apply, projEquiv_symm_proj]

lemma range_genuineLocFin : Set.range P.genuineLocFin = P.D := by
  rw [← P.range_locFin]
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (P.genuineLocFin_apply x).symm⟩
  · rintro _ ⟨⟨w,u⟩, rfl⟩
    exact ⟨_, P.genuineLocFin_proj w u⟩

lemma genuineLocFin_mem (x) : P.genuineLocFin x ∈ P.D := P.locFin_mem _

lemma gal_genuineLocFin (x) :
    ZF.gal K ι (P.genuineLocFin x) = P.loc.galMap (LocalWeil.toGalois _ x.1) := by
  rw [genuineLocFin_apply, gal_locFin, proj_projEquiv_symm]

lemma time_genuineLocFin (x) : (P.genuineLocFin x).1 = LocalWeil.ntime _ x.1 := by
  rw [genuineLocFin_apply, time_locFin, proj_projEquiv_symm]

lemma genuineLocFin_isProperMap : IsProperMap P.genuineLocFin :=
  P.locFin_isProperMap.comp (P.projEquiv.symm.toHomeomorph.isProperMap.prodMap isProperMap_id)

end

lemma genuineLocFin_injective [GenuineLocal K] :
    Function.Injective P.genuineLocFin := by
  intro x y h
  rw [genuineLocFin_apply, genuineLocFin_apply] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (P.locFin_injective h)
  exact Prod.ext (P.projEquiv.symm.injective h1) h2

lemma genuineLocFin_isClosedEmbedding [GenuineLocal K] :
    IsClosedEmbedding P.genuineLocFin :=
  IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨map_continuous _, P.genuineLocFin_injective, P.genuineLocFin_isProperMap.isClosedMap⟩

end Prolong
end OAI.NumberTheory.Langlands
