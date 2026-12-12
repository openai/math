module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.NativeDefs

import OAI.NumberTheory.Transcendence.Groups.Affine.Locus
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.Groups.Group.Basic
import OAI.NumberTheory.Transcendence.Shared.AffineDimension

/-! Corroborating the arithmetic group and torsor assertions over native fields. -/

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open MumfordTate Matrix Arith.Local Deep Filter

variable {n : Type} [DecidableEq n] [Fintype n]
variable {K : IntermediateField ℚ ℂ}

public lemma IsModelTorsor.of_coset {P : GL n ℂ} {H : Subgroup (GL n ℂ)}
    (hd : DefinedOver ℚ (SetLike.coe H))
    (hc : zClosureOver K {P} = {q | P⁻¹ * q ∈ H}) :
    IsModelTorsor {P} K H := by
  refine ⟨⟨P, subset_modelPoints K (Set.mem_singleton P)⟩, ?_⟩
  intro A _ _ _ x
  rw [← modelPoints_zClosureOver]
  intro hx g
  rw [← hd.modelPoints_base_change K]
  constructor
  · intro hy
    rw [← inv_mul_cancel_left x g]
    let S := zClosureOver K {P}
    have hi : x⁻¹ ∈ modelPoints K (Inv.inv '' S) A :=
      modelPoints_inv (Set.mapsTo_image ..) hx
    have hd' : DefinedOver K S := definedOver_zClosureOver
    have e : EquivariantOver K (Inv.inv : GL n ℂ → GL n ℂ) := by
      intro σ hσ x
      simp
    apply (hd'.image e).modelPoints_mul _ hi hy
    unfold S; rw [hc]
    rintro _ ⟨a, ha, rfl⟩ b hb
    change a⁻¹ * b ∈ H
    simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using
      H.mul_mem (H.inv_mem ha) hb
  · intro hg
    exact definedOver_zClosureOver.modelPoints_mul (by
      rw [hc]
      intro a ha b hb
      simp only [Set.mem_ofPred_eq, ← mul_assoc]
      exact H.mul_mem ha hb) hx hg

variable [NumberField K]
variable {X : Sys K n}

public lemma ComparisonResults.componentQuotient (h : X.ComparisonResults) :
    X.ComponentQuotient := by
  let N := (zIdentityComponent X.group).subgroupOf X.group
  let π := QuotientGroup.mk' N
  have hπ (x y : X.group) : π x = π y ↔ y.val ∈ X.componentOf x := by
    rw [h.components.component x.prop, h.mt_eq]
    exact QuotientGroup.eq
  let ℓ₀ : Nat.Primes := ⟨2, Nat.prime_two⟩
  have : N.FiniteIndex := (zOpen_zIdentityComponent X.group).finiteIndex
  refine ⟨_, inferInstance, inferInstance, π,
    π.comp ((h.etale.rhoHom ℓ₀).codRestrict X.group (X.rho_mem_group ℓ₀)),
    QuotientGroup.mk'_surjective _, ?_, hπ, ?_⟩
  · intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N z
    obtain ⟨σ,hσ⟩ := h.components.hits_component x.prop ℓ₀
    exact ⟨σ, ((hπ _ _).mpr hσ).symm⟩
  · intro ℓ σ
    exact (hπ _ _).mpr (h.components.same_component ℓ₀ ℓ σ)

public lemma mem_modelAt_iff {F : Type} [Field F] [Algebra F ℂ]
    {s : Set (GL n ℂ)} {E : Type} [Field E] (i : F →+* E) (j : E →+* ℂ)
    (h : ∀ x, j (i x) = algebraMap F ℂ x) (g : GL n E) :
    g ∈ modelAt F s i ↔
      GeneralLinearGroup.map j g ∈ relationLocus F s := by
  let := i.toAlgebra
  let f : E →ₐ[F] ℂ := { j with commutes' := h }
  exact (modelPoints.map_mem_iff (s := s) f.injective).symm

public lemma modelMem_of_image {s : Set (GL n ℂ)} {E : Type} [Field E] [Algebra ℚ E]
    (j : E →+* ℂ) {g : GL n E} (h : GeneralLinearGroup.map j g ∈ s) :
    g ∈ modelPoints ℚ s E :=
  (modelPoints.map_mem_iff (j.toRatAlgHom).injective).mp (subset_modelPoints ℚ h)

private lemma localClass (hd : X.IsDeRham)
    {p : Nat.Primes} (hc : ∀ ι, X.Crystalline p ι)
    {ι : qbar →+* Qpbar p} {L : IntermediateField ℚ ℂ}
    {embed : (qbar →+* Qpbar p) → (L →+* Qpbar p)}
    (he : ∀ κ x, pEmbedAlg p κ (embed κ x) = (x : ℂ))
    (hq : ∃ q ∈ relationLocus L {X.P}, IsRationalPoint qbar q)
    {H : Subgroup (GL n ℂ)} (h : X.HasFrobeniusClass pPhi p ι L H) :
    X.LocalClass p ι L embed H := by
  obtain ⟨s, hs, hs', h⟩ := h
  refine ⟨s, hs, hs', fun κ hκ => ?_⟩
  obtain ⟨het, hcr⟩ := h κ hκ
  refine ⟨fun ℓ hℓ σ hσ => modelMem_of_image (stdEmb ℓ) ?_, ?_, ?_⟩
  · rw [← ssPart_map, hd.etale.map_rhoAdic]
    exact het ℓ hℓ σ hσ
  · obtain ⟨q,hq,r⟩ := hq
    obtain ⟨q, rfl⟩ := isRationalPoint_gl_iff_range.mp r
    refine ⟨GeneralLinearGroup.map κ q, (mem_modelAt_iff _ _ (he κ) _).mpr ?_⟩
    exact (show GeneralLinearGroup.map (pEmbedAlg p κ) (GeneralLinearGroup.map κ q) =
        GeneralLinearGroup.map (algebraMap _ _) q from Units.ext (Matrix.ext fun _ _ =>
          pEmbedAlg_ι ..)).symm ▸ hq
  · refine ⟨((hc κ).inverse.crLocal_unit hd).unit, rfl, ?_⟩
    intro b q hq
    have hb : GeneralLinearGroup.map (pEmbedAlg p κ) b = X.cr pPhi p κ :=
      Units.ext ((hc κ).inverse.crLocal_emb hd)
    obtain ⟨hq',hq''⟩ := hcr _ ((mem_modelAt_iff _ _ (he κ) _).mp hq)
    refine ⟨modelMem_of_image (pEmbedAlg p κ) ?_, modelMem_of_image (pEmbedAlg p κ) ?_⟩
    · rwa [map_mul, map_mul, map_inv, hb]
    · rwa [← ssPart_map, map_mul, map_mul, map_inv, hb]

public theorem model_dimension {s : Set (GL n ℂ)}
    (hi : ZIrreducible s) (hd : DefinedOver ℚ s) :
    ringKrullDim (modelCoords ℚ s) = (zdim s : ℕ) := by
  have : IsDomain (modelCoords ℚ s) :=
    hd.modelCoords_eq_rcoords.symm ▸ hi.isDomain_rcoords ℚ
  rw [Algebra.FiniteType.ringKrullDim_eq_trdeg ℚ, hd.modelCoords_eq_rcoords,
    hd.trdeg_rcoords]
  simp

public theorem nativeTheorem : NativeTheorem := by
  intro K _ n _ _ X hd hc h hf
  refine {
    monodromy := ?_
    components := h.componentQuotient
    purity := ?_
    dimensionMT := model_dimension ?_ (X.definedOver_mt _)
    torsor := .of_coset X.definedOver_group h.period.generic
    component_torsor := .of_coset (X.definedOver_mt _) h.period.generic_qbar
    pPeriod := ?_
    frobenius := ?_
  }
  · intro ℓ f
    let := (stdEmb ℓ).toAlgebra
    rw [X.definedOver_group.map_GLRelations ℚ_[ℓ], ← h.components.monodromy_closure ℓ,
      GLRelations_zClosure, mem_GLRelations, Set.forall_mem_range]
    let i := Algebra.ofId ℚ_[ℓ] ℂ
    refine forall_congr' fun σ => ?_
    rw [← show GeneralLinearGroup.map i.toRingHom (X.rhoAdic ℓ σ) = X.rho ℓ σ from
      hd.etale.map_rhoAdic ℓ σ, aeval_glEntries_map, map_eq_zero i]
  · intro M hm w
    rw [← hm.W_eq]
    exact ⟨fun hw => ⟨hw.W_eq_bot (by omega),
      hw.W_eq_top_of_exhaustive h.mhs.exhausts⟩,
      fun hw => pureWeight_of_W hw.1 hw.2⟩
  · rw [h.mt_eq]
    exact zIrreducible_zIdentityComponent ..
  · intro p ι
    rw [mem_modelAt_iff _ (pEmbed p ι) (pEmbed_alg p ι),
      hd.map_ppD, ← h.period.locus_qbar]
    exact h.period.pp_mem p ι
  · obtain ⟨q,hq,hq',hr⟩ := hf.transportPoint
    filter_upwards [hc,hf.classes] with p hp he ι
    exact ⟨localClass hd hp (pEmbedAlg_emb K) ⟨q,hq,hr⟩ (he ι).1,
      localClass hd hp (pEmbedAlg_ι p) ⟨q,hq',hr⟩ (he ι).2⟩

end OAI.NumberTheory.Transcendence.Groups.RSys
