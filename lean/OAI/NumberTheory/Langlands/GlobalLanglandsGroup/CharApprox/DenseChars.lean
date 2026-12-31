module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CharApprox.LocalLog
public import OAI.NumberTheory.Langlands.AdeleBasic
public import OAI.NumberTheory.Langlands.HeckeUnitary

/-!
# Simultaneous approximation by unitary Hecke characters

Fix one auxiliary place. Idèles trivial at that place inject into the class group.
Dense image on duals gives approximation at every other place.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CharApprox

open Filter Set
open scoped Topology

lemma localLog_eq_one {K : Type} [NontriviallyNormedField K] [LocalFld K] (x : Kˣ) :
    localLog K x = 1 ↔ ‖(x : K)‖ = 1 := by
  change Real.log (modulus K x) = 0 ↔ _
  rw [← Real.exp_eq_exp, Real.exp_log (LocalChar.modulus_pos K x), Real.exp_zero, coe_modulus]
  exact ⟨fun h ↦ (pow_left_strictMonoOn₀ (absDegree_pos K).ne').injOn
    (norm_nonneg _) (show (0 : ℝ) ≤ 1 from zero_le_one) (h.trans (one_pow _).symm),
    fun h ↦ by rw [h, one_pow]⟩

variable {F : Type} [Field F] [NumberField F]

lemma compact_maximal :
    IsCompact {x : Idele F | ∀ v, localLog _ (Idele.eval v x) = 1} := by
  let V (v : Place F) : Set v.Compˣ := localLog _ ⁻¹' {1}
  have h (v) : V v ⊆ (v.ringUnits : Set v.Compˣ) := by
    cases v with
    | finite v =>
      intro x hx
      have h := (localLog_eq_one x).mp hx
      change ‖(x : v.Comp)‖ ≤ 1 ∧ ‖((x⁻¹ : v.Compˣ) : v.Comp)‖ ≤ 1
      rw [Units.val_inv_eq_inv_val, norm_inv, h, inv_one]
      exact ⟨le_rfl, le_rfl⟩
    | infinite v => exact fun _ _ ↦ ⟨trivial, trivial⟩
  exact (Idele.equiv F).toHomeomorph.isClosedEmbedding.isCompact_preimage
    (RestrictedProduct.isCompact_box
      (fun v ↦ (proper_localLog _).isCompact_preimage isCompact_singleton)
      (.of_forall h))

variable (w : Place F)

/-- Idèles trivial at the auxiliary place. -/
abbrev Away := (Idele.eval w).ker

lemma closed_away : IsClosed (Away w : Set (Idele F)) :=
  isClosed_eq (Idele.eval w).continuous continuous_const

def inc : Away w →ₜ* Idele F where
  __ := (Away w).subtype
  continuous_toFun := continuous_subtype_val

def awayMap : Away w →ₜ* IdeleClass F := (IdeleClass.mk F).comp (inc w)

lemma awayMap_injective : Function.Injective (awayMap w) := by
  refine (injective_iff_map_eq_one _).mpr fun x h ↦ ?_
  obtain ⟨a, ha⟩ := (IdeleClass.mk_eq_one x.1).mp h
  have ha1 : a = 1 := by
    have : Idele.eval w (Idele.principal F a) = 1 := ha ▸ x.2
    refine Units.ext ((algebraMap F w.Comp).injective ?_)
    rw [Units.val_one, map_one]
    exact congrArg Units.val this
  rw [ha1, map_one] at ha
  exact Subtype.ext ha.symm

def single {v : Place F} (hv : v ≠ w) : v.Compˣ →ₜ* Away w where
  toFun x := ⟨Idele.single v x, Idele.single_of_ne hv.symm _⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
  continuous_toFun := (Idele.single v).continuous.subtype_mk _

def U : Subgroup (Away w) where
  carrier := {x | ∀ v, localLog _ (Idele.eval v (inc w x)) = 1}
  one_mem' v := by simp only [map_one]
  mul_mem' hx hy v := by rw [map_mul, map_mul, map_mul, hx, hy, one_mul]
  inv_mem' hx v := by rw [map_inv, map_inv, map_inv, hx, inv_one]

lemma eventually_eq_U (ω : PontryaginDual (Away w)) :
    ∀ᶠ η in 𝓝 ω, ∀ x ∈ U w, η x = ω x := by
  have : CompactSpace (U w) := isCompact_iff_compactSpace.mp
    ((closed_away w).isClosedEmbedding_subtypeVal.isCompact_preimage compact_maximal)
  let i : U w →ₜ* Away w :=
    { (U w).subtype with continuous_toFun := continuous_subtype_val }
  have h := (PontryaginDual.map i).continuous.continuousAt (x := ω)
  have he : ∀ᶠ ξ in 𝓝 (PontryaginDual.map i ω), ξ = PontryaginDual.map i ω := by
    simp [nhds_discrete]
  filter_upwards [h.tendsto.eventually he] with η hη
  exact fun x hx ↦ DFunLike.congr_fun hη ⟨x, hx⟩

lemma single_mem_U {v : Place F} (hv : v ≠ w) {x : v.Compˣ}
    (hx : ‖(x : v.Comp)‖ = 1) : single w hv x ∈ U w := by
  intro u
  change localLog _ (Idele.single v x u) = 1
  by_cases h : u = v
  · subst u
    rwa [Idele.single_same, localLog_eq_one]
  rw [Idele.single_of_ne h, map_one]

lemma exists_local_approx
    (hd : DenseRange (PontryaginDual.map (awayMap w)))
    (S : Finset (Place F)) (hw : w ∉ S)
    (χ : ∀ v : Place F, PontryaginDual v.Compˣ)
    (P : ∀ v : Place F, PontryaginDual v.Compˣ → Prop)
    (hP : ∀ v ∈ S, ∀ᶠ ξ in 𝓝 (χ v), P v ξ) :
    ∃ Ψ : PontryaginDual (IdeleClass F),
      (∀ v ∈ S, P v (PontryaginDual.map (IdeleClass.single v) Ψ)) ∧
      ∀ v ∉ S, v ≠ w → ∀ x : v.Compˣ, ‖(x : v.Comp)‖ = 1 →
        Ψ (IdeleClass.single v x) = 1 := by
  let ω : PontryaginDual (Away w) := {
    toFun x := ∏ v ∈ S, χ v (Idele.eval v (inc w x))
    map_one' := by simp only [map_one, Finset.prod_const_one]
    map_mul' := by intros; simp only [map_mul, Finset.prod_mul_distrib]
    continuous_toFun := continuous_finsetProd _ fun v _ ↦
      (map_continuous _).comp ((Idele.eval v).continuous.comp (inc w).continuous) }
  have hv (v : S) : (v : Place F) ≠ w := fun h ↦ hw (h ▸ v.property)
  have he : ∀ᶠ η in 𝓝 ω, ∀ v : S, P v (PontryaginDual.map (single w (hv v)) η) := by
    refine eventually_all.mpr ?_
    rintro ⟨v, hvS⟩
    let r := PontryaginDual.map (single w (hv ⟨v, hvS⟩))
    have : r ω = χ v := by
      refine DFunLike.ext _ _ fun x ↦ ?_
      change ∏ u ∈ S, χ u (Idele.single v x u) = _
      rw [Finset.prod_eq_single_of_mem v hvS, Idele.single_same]
      intro u _ hu
      rw [Idele.single_of_ne hu, map_one]
    refine (map_continuous r).continuousAt.tendsto.eventually (p := P v) ?_
    rw [this]
    exact hP v hvS
  obtain ⟨_, ⟨Ψ, rfl⟩, hΨ, hU⟩ :=
    ((mem_closure_iff_frequently.mp (hd ω)).and_eventually (he.and (eventually_eq_U w ω))).exists
  refine ⟨Ψ, fun v h ↦ hΨ ⟨v, h⟩, ?_⟩
  intro v hv' hw' x hx
  refine (hU _ (single_mem_U w hw' hx)).trans ?_
  change ∏ u ∈ S, χ u (Idele.single v x u) = 1
  refine Finset.prod_eq_one fun u hu ↦ ?_
  rw [Idele.single_of_ne (fun (e : u = v) ↦ hv' (e ▸ hu)), map_one]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CharApprox
