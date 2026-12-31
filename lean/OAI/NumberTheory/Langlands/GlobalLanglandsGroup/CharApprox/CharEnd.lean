module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CharApprox.CharProof
public import OAI.Analysis.Langlands.PontryaginAPI
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CharApprox.Ray
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CharApprox.RealDual

/-! Pontryagin duality steps completing the character extensions. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CharApprox

open Analysis.Langlands Langlands

open Filter Multiplicative
open scoped Topology

lemma near_freq (pd : PontryaginAPI.{0,0})
    (K : Type) [NontriviallyNormedField K] [LocalFld K] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ ξ : PontryaginDual Kˣ in 𝓝 1, ∃ t : ℝ, |t| < ε ∧
      ξ.toUnits = LocalChar.normPow K (t * Complex.I) := by
  let f := (PontryaginDual.map (localLog K)).comp realFreq
  have hop : IsOpenMap f :=
    ((pd.open_iff _).mpr (proper_localLog K)).comp realFreq_open
  have h : f '' {t | |t.toAdd| < ε} ∈ 𝓝 1 := by
    rw [← map_one f]
    refine hop.image_mem_nhds ?_
    have hc : Continuous (toAdd : Multiplicative ℝ → ℝ) := continuous_id
    exact (isOpen_lt hc.abs continuous_const).mem_nhds (by simpa using hε)
  filter_upwards [h]
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨t.toAdd, ht, DFunLike.ext _ _ fun x ↦ Units.ext (coe_realFreq t (localLog K x))⟩

lemma away_dense (pd : PontryaginAPI.{0,0}) {F : Type} [Field F] [NumberField F]
    [T2Space (IdeleClass F)] [LocallyCompactSpace (IdeleClass F)]
    (w : Place F) : DenseRange (PontryaginDual.map (awayMap w)) := by
  have := (closed_away w).locallyCompactSpace
  exact (pd.dense_iff _).mpr (awayMap_injective w)

/-- Extend along an open homomorphism, provided the character kills the kernel. -/
lemma extend_open (pd : PontryaginAPI.{0,0})
    {G H : Type} [CommGroup G] [CommGroup H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    (f : G →ₜ* H) (hf : IsOpenMap f) (χ : PontryaginDual G)
    (hk : ∀ g, f g = 1 → χ g = 1) :
    ∃ ψ : PontryaginDual H, ∀ g, ψ (f g) = χ g := by
  let S := f.toMonoidHom.range
  have hS : IsClosed (S : Set H) := S.isClosed_of_isOpen hf.isOpen_range
  let r : G →* S := f.toMonoidHom.rangeRestrict
  have hr : Function.Surjective r := f.toMonoidHom.rangeRestrict_surjective
  have hrq : Topology.IsQuotientMap r :=
    (hf.subtype_mk _).isQuotientMap ((map_continuous f).subtype_mk _) hr
  let χ' : {x : G →* Circle // r.ker ≤ x.ker} :=
    ⟨χ, fun g hg ↦ hk g (congrArg Subtype.val (show r g = 1 from hg))⟩
  let χ₀ : S →* Circle := r.liftOfSurjective hr χ'
  have he : ⇑χ₀ ∘ r = χ :=
    congrArg (fun x : {x : G →* Circle // r.ker ≤ x.ker} ↦ ⇑x.1)
      ((r.liftOfSurjective hr).symm_apply_apply χ')
  let χ₁ : PontryaginDual S :=
    { χ₀ with continuous_toFun := hrq.continuous_iff.mpr (he ▸ map_continuous χ) }
  let i : S →ₜ* H := { S.subtype with continuous_toFun := continuous_subtype_val }
  have : LocallyCompactSpace S := hS.locallyCompactSpace
  obtain ⟨ψ, hψ⟩ := pd.surjective i hS.isClosedEmbedding_subtypeVal χ₁
  exact ⟨ψ, fun g ↦ (DFunLike.congr_fun hψ (r g)).trans (congrFun he g)⟩

theorem rat_extension (pd : PontryaginAPI.{0,0})
    [LocallyCompactSpace (IdeleClass ℚ)] [T2Space (IdeleClass ℚ)] :
    RatCharacterExtension := by
  intro v χ hχ hm
  obtain ⟨m, hm, hm1⟩ := hm
  obtain ⟨d, hd⟩ := ray_powers v m hm
  let H := ray v d
  let i : H →ₜ* Idele ℚ := { H.subtype with continuous_toFun := continuous_subtype_val }
  let f := (IdeleClass.mk ℚ).comp i
  have hf : IsOpenMap f :=
    (IdeleClass.isOpenQuotientMap_mk ℚ).isOpenMap.comp (ray_open v d).isOpenMap_subtype_val
  let ω := PontryaginDual.map ((Idele.eval v.toPlace).comp i) hχ.toDual
  have hker : ∀ g, f g = 1 → ω g = 1 := by
    intro g hg
    obtain ⟨a, ha⟩ := (IdeleClass.mk_eq_one g.1).mp hg
    obtain ⟨b, rfl⟩ := hd a (ha.symm ▸ g.property)
    suffices χ (Idele.eval v.toPlace g.1) = 1 from Subtype.ext (congrArg Units.val this)
    rw [← ha, map_pow, map_pow, map_pow, ← ContinuousMonoidHom.pow_apply, hm1]
    rfl
  obtain ⟨Ψ, hΨ⟩ := extend_open pd f hf ω hker
  let ψ : HeckeChar ℚ := Ψ.toUnits
  have eqn (w : Place ℚ) (x) (hx : Idele.single w x ∈ H) :
      ψ.localComponent w x = χ ((Idele.single w x) v.toPlace) :=
    Units.ext (congrArg Subtype.val (hΨ ⟨_, hx⟩))
  refine ⟨ψ, Ψ.isUnitary_toUnits, DFunLike.ext _ _ (fun x ↦ ?_), fun w ↦ DFunLike.ext _ _ ?_⟩
  · rw [eqn _ _ (single_mem_ray ..), Idele.single_same]
  · intro x
    rw [eqn _ _ (arch_mem_ray ..), Idele.single_of_ne (by nofun), map_one]
    rfl

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CharApprox
