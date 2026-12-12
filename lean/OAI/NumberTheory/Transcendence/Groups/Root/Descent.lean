module

public import OAI.NumberTheory.Transcendence.Groups.Lie.Torus
import OAI.NumberTheory.Transcendence.Groups.Affine.Descent
import OAI.NumberTheory.Transcendence.Groups.Affine.Dimension

/-!
# Cocharacters conjugate into an algebraically closed field of definition

Direct argument. Start with a maximal torus T, and a change B into
diagonal coordinates. The cocharacters of T are defined over the rationals
in these coordinates. Change back using some B' over K, chosen so that all
the cocharacters still lie within G; this is possible by algebraic closure.
This carries T to another maximal torus; every cocharacter is conjugate
into it, as required.
-/

public section

namespace OAI.NumberTheory.Transcendence.Groups.Root

open Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}

lemma choose_diagonal (ht : IsTorus T) :
    ∃ (B : GL n ℂ) (χ : n → T →* ℂˣ),
      (∀ i, Regular (χ i)) ∧
      ∀ t : T, (B⁻¹ * t.val * B).val = diagonal (fun i => (χ i t : ℂ)) := by
  -- Cf. SSDiagonal.diagonal_of_basis
  let b' := Pi.basisFun ℂ n
  obtain ⟨b, χ, h⟩ := ((diagonalizable_iff_split T).mp ht.diagonalizable).exists_basis b'
  let B : GL n ℂ :=
    ⟨b'.toMatrix b, b.toMatrix b',
     by rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self],
     by rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]⟩
  refine ⟨B, χ, fun i => (coeffRegular_taut _).regular_weight (fun hz => ?_), fun t => ?_⟩
  · exact b.ne_zero i ((SetLike.ext_iff.mp hz _).mp (h i))
  have entry (i j) : B.val i j = b j i := Pi.basisFun_repr ..
  have e : t.val.val * B.val = B.val * diagonal (fun i => (χ i t : ℂ)) := by
    ext i j
    rw [mul_diagonal, entry, mul_comm, mul_apply]
    simp only [entry]
    exact congrFun (h j t) i
  rw [mul_assoc, Units.val_mul, Units.val_mul, e, ← mul_assoc, Units.inv_mul, one_mul]

lemma choose_torus_form (ht : IsTorus T) :
    ∃ B : GL n ℂ, ∀ (ν : ℂˣ →* GL n ℂ), Regular ν → (∀ t, ν t ∈ T) →
      ∀ σ : GalC, ∀ t, twist σ (B⁻¹ * ν t * B) = B⁻¹ * ν (twist σ t) * B := by
  obtain ⟨B, χ, hr, he⟩ := choose_diagonal ht
  refine ⟨B, fun ν hν hm σ t => ?_⟩
  let f : ℂˣ →* T := ν.codRestrict T hm
  have hf : Regular f := hν.subtype_mk _
  apply Units.ext
  change (B⁻¹ * (f t).val * B).val.map σ = (B⁻¹ * (f _).val * B).val
  rw [he, he]
  ext i j
  rcases eq_or_ne i j with rfl|h
  · obtain ⟨z,hz⟩ := (regular_iff_zpowGroupHom ((χ i).comp f)).mp ((hr i).comp hf)
    simp only [Matrix.map_apply, diagonal_apply_eq, ← MonoidHom.comp_apply, ← hz]
    simp; rfl
  · simp [h]

lemma isMaxTorus_of_dim [TorusTheory]
    (hG : ZClosed (SetLike.coe G)) (ht : IsMaxTorus G T)
    {S : Subgroup (GL n ℂ)} (hs : IsTorus S) (hle : S ≤ G)
    (hd : zdim (SetLike.coe T) ≤ zdim (SetLike.coe S)) :
    IsMaxTorus G S := by
  refine ⟨hs, hle, fun U hu hsu hug => ?_⟩
  by_contra h
  have hlt := hu.connected.zIrreducible_subgroup.zdim_lt hs.closed ⟨1,S.one_mem⟩
    (show S < U from lt_of_le_of_ne hsu (Ne.symm h))
  obtain ⟨g,-,hg⟩ := TorusTheory.conjugate_into hG ht hu hug
  have hsub : SetLike.coe U ⊆ MulAut.conj g⁻¹ '' SetLike.coe T := by
    intro u hmem
    exact ⟨_, hg u hmem, by simp [mul_assoc]⟩
  exact hlt.not_ge ((zdim_mono hsub).trans ((regular_mulAut_conj _).zdim_image_le.trans hd))

lemma isMaxTorus_conj [TorusTheory]
    (hG : ZClosed (SetLike.coe G)) (ht : IsMaxTorus G T)
    (g : GL n ℂ) (hm : ∀ t ∈ T, g * t * g⁻¹ ∈ G) :
    IsMaxTorus G (T.map (MulAut.conj g).toMonoidHom) := by
  apply isMaxTorus_of_dim hG ht
  · simpa [MonoidHom.range_comp] using ht.range ((MulAut.conj g).toMonoidHom.comp T.subtype)
      ((regular_mulAut_conj _).comp regular_subtype_val)
  · rintro _ ⟨t,ht,rfl⟩; exact hm t ht
  · refine le_trans (zdim_mono ?_) (regular_mulAut_conj g⁻¹).zdim_image_le
    intro t ht
    exact ⟨_, ⟨t, ht, rfl⟩, by simp [MulAut.conj_apply, mul_assoc]⟩

lemma torus_le_of_cochars [LieTheory]
    (hG : ZClosed (SetLike.coe G)) (ht : IsTorus T)
    (hm : ∀ (ν : ℂˣ →* GL n ℂ), Regular ν → (∀ t, ν t ∈ T) →
      ∀ t, ν t ∈ G) : T ≤ G := by
  rw [ht.closed.lieAPI.le_iff_lieOf_le ht.connected hG]
  change (lieOf T).toSubmodule ≤ (lieOf G).toSubmodule
  rw [← ht.span_cocharacters, Submodule.span_le]
  intro x hx
  obtain ⟨ν,hν,hνt,rfl⟩ := ht.mem_cocharacters.mp hx
  exact cocharDeriv_mem ν hν (hm ν hν hνt)

variable {K : Type} [Field K] [Algebra K ℂ] [IsAlgClosed K]

lemma exists_maxTorus_descent [TorusTheory] (hG : ZClosed (SetLike.coe G))
    (hq : DefinedOver K (SetLike.coe G)) :
    ∃ S, IsMaxTorus G S ∧ ∀ (ν : ℂˣ →* GL n ℂ), Regular ν → (∀ t, ν t ∈ S) →
      EquivariantOver K ν := by
  obtain ⟨T,ht⟩ := exists_isMaxTorus G
  obtain ⟨B,hB⟩ := choose_torus_form ht.toIsTorus
  let s := {D | ∀ (ν : ℂˣ →* GL n ℂ), Regular ν → (∀ t, ν t ∈ T) →
    ∀ t, D * (B⁻¹ * ν t * B) * D⁻¹ ∈ G}
  have hs : ZClosed s := by
    refine zClosed_setOf_forall fun ν => zClosed_setOf_forall fun hν =>
      zClosed_setOf_forall fun hm => zClosed_setOf_forall fun t => ?_
    exact hG.preimage ((regular_id'.mul regular_const).mul regular_id'.inv)
  have hd : DefinedOver K s := by
    intro σ hσ D hD ν hν hm t
    have h := hq σ hσ (hD ν hν hm (twist σ.symm t))
    rw [twist_mul, twist_mul, twist_inv, hB ν hν hm] at h
    simpa using h
  have hb : B ∈ s := by
    intro ν hν hm t
    simpa [mul_assoc] using ht.le (hm t)
  obtain ⟨D,hD,hDq⟩ := hs.exists_isRationalPoint hd ⟨B,hb⟩
  let g := D * B⁻¹
  have hle : T ≤ G.comap (MulAut.conj g).toMonoidHom := by
    refine torus_le_of_cochars (hG.preimage (regular_mulAut_conj g)) ht.toIsTorus ?_
    intro ν hν hm t
    change g * ν t * g⁻¹ ∈ G
    simpa [g, mul_assoc] using hD ν hν hm t
  refine ⟨_, isMaxTorus_conj hG ht g (fun _ h => hle h), ?_⟩
  intro ν hν hm σ hσ t
  let μ := (MulAut.conj g⁻¹).toMonoidHom.comp ν
  have hm' (t) : μ t ∈ T := by
    obtain ⟨u,hu,he⟩ := hm t
    change g⁻¹ * ν t * g⁻¹⁻¹ ∈ T
    rw [← he]
    simpa [mul_assoc] using hu
  have e (t) : ν t = D * (B⁻¹ * μ t * B) * D⁻¹ := by
    change _ = D * (B⁻¹ * (g⁻¹ * ν t * g⁻¹⁻¹) * B) * D⁻¹
    simp [g, mul_assoc]
  rw [e t, e (twist σ t), twist_mul, twist_mul,
    hB μ ((regular_mulAut_conj _).comp hν) hm', twist_inv, hDq σ hσ]

lemma conj_cochar_descent [TorusTheory] (hG : ZClosed (SetLike.coe G))
    (hq : DefinedOver K (SetLike.coe G))
    (μ : ℂˣ →* GL n ℂ) (hμ : Regular μ) (hm : ∀ t, μ t ∈ G) :
    ∃ g ∈ G, EquivariantOver K (fun t => g * μ t * g⁻¹) := by
  obtain ⟨S,hs,h⟩ := exists_maxTorus_descent hG hq
  obtain ⟨g,hg,hgs⟩ := TorusTheory.conjugate_cochar hG hs μ hμ hm
  exact ⟨g,hg,h ((MulAut.conj g).toMonoidHom.comp μ) ((regular_mulAut_conj g).comp hμ) hgs⟩

end OAI.NumberTheory.Transcendence.Groups.Root
