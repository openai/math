module
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

public import OAI.NumberTheory.Langlands.FiniteIdeleStructure
import OAI.NumberTheory.Langlands.FractionalIdealOfIdele
import OAI.NumberTheory.Langlands.RatComp

/-!
# The norm-one idele classes of ℚ are just the finite integral units.
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

namespace Idele

variable (K)

instance : CompactSpace (finiteUnits K) :=
  isCompact_iff_compactSpace.mp (isCompact_finiteUnits K)

/-- Finite integral units as a product. -/
def finiteUnitsPi : finiteUnits K ≃ₜ* (∀ v : FinPlace K, v.toPlace.ringUnits) := by
  let f : finiteUnits K →* (∀ v : FinPlace K, v.toPlace.ringUnits) :=
    { toFun := fun x v => ⟨x.val v.toPlace, (mem_finiteUnits.mp x.property).1 v⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hb : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply DFunLike.ext
      rintro (v|v)
      · exact congrArg Subtype.val (congrFun h v)
      · rw [(mem_finiteUnits.mp x.property).2, (mem_finiteUnits.mp y.property).2]
    · intro y
      let x : FiniteIdele K :=
        RestrictedProduct.mkUnit (fun v => (y v).val) (Eventually.of_forall fun v => (y v).property)
      have hv (v : FinPlace K) : ofFinite K x v.toPlace = (y v).val := ofFinite_finite ..
      have hx : ofFinite K x ∈ finiteUnits K :=
        mem_finiteUnits.mpr ⟨fun v => hv v ▸ (y v).property, ofFinite_infinite K x⟩
      exact ⟨⟨_, hx⟩, funext (fun v => Subtype.ext (hv v))⟩
  have hc : Continuous f := continuous_pi fun v =>
    ((eval v.toPlace).continuous.comp continuous_subtype_val).subtype_mk _
  exact { (MulEquiv.ofBijective f hb),
          (Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed hc hc.isClosedMap with }

@[simp] theorem finiteUnitsPi_val (x : finiteUnits K) (v : FinPlace K) :
    (finiteUnitsPi K x v).val = x.val v.toPlace := by rfl

instance : TotallyDisconnectedSpace (finiteUnits K) := by
  have (v : FinPlace K) : TotallyDisconnectedSpace v.toPlace.ringUnits := by
    let f (x : v.toPlace.ringUnits) : v.Comp := x.val.val
    have hf : IsEmbedding f := Units.isEmbedding_val₀.comp IsEmbedding.subtypeVal
    exact hf.toHomeomorph.symm.totallyDisconnectedSpace
  exact (finiteUnitsPi K).symm.toHomeomorph.totallyDisconnectedSpace

end Idele

namespace IdeleClass

open Langlands

theorem level_empty_rat : level (K := ℚ) ∅ = ⊤ := by
  have : IsPrincipalIdealRing (𝓞 ℚ) :=
    IsPrincipalIdealRing.of_surjective _ Rat.ringOfIntegersEquiv.symm.surjective
  exact level_empty_of_pid ℚ

private theorem choice_sign (x : Idele ℚ) (hx : x ∈ Idele.level ∅) (hx' : x ∈ Idele.modOne ℚ)
    (v : InfinitePlace ℚ) :
    x v.toPlace = 1 ∨ (x v.toPlace).val = -1 := by
  have h := (Idele.mem_modOne_iff_time ..).mp hx'
  have hv : localTime _ (x v.toPlace) = 1 := by
    apply Multiplicative.toAdd.injective
    rw [← h, Idele.time_level hx, Fintype.sum_subsingleton _ v]
  have : |v.ratCompEquiv (x v.toPlace).val| = 1 := by
    rw [← Real.norm_eq_abs, v.norm_ratCompEquiv, norm_of_localTime, hv]
    simp
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp this with h | h
  · left
    exact Units.ext (v.ratCompEquiv.injective (by simpa using h))
  · right
    exact v.ratCompEquiv.injective (by simpa)

/-- Over ℚ the module-one idele classes are represented by finite integral units. -/
theorem modOne_rat : modOne ℚ = finiteUnits ℚ := by
  refine le_antisymm ?_ (by
    rintro _ ⟨x, hx, rfl⟩
    exact (mk_mem_modOne _).mpr (Idele.finiteUnits_le_modOne ℚ hx))
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_level (s := ∅) |>.mp (level_empty_rat ▸ Subgroup.mem_top y)
  let v : InfinitePlace ℚ := Classical.ofNonempty
  have hm {z : Idele ℚ} (hz : z ∈ Idele.level ∅) (hz' : z v.toPlace = 1) :
      z ∈ Idele.finiteUnits ℚ :=
    Idele.mem_finiteUnits.mpr ⟨(Idele.mem_level_empty _).mp hz, fun w => Subsingleton.elim v w ▸ hz'⟩
  rcases choice_sign x hx ((mk_mem_modOne _).mp hy) v with h|h
  · exact ⟨x, hm hx h, rfl⟩
  · refine ⟨x * Idele.principal ℚ (Idele.fromUnit ℚ (-1)), hm
      (mul_mem hx (Idele.principal_fromUnit_mem_level _)) ?_, ?_⟩
    · apply Units.ext
      simp [Idele.fromUnit, h]
    · change mk ℚ _ = _
      simp

variable (K)

/-- Finite units embed without identifications in classes. -/
def finiteUnitsEquiv : Idele.finiteUnits K ≃ₜ* finiteUnits K := by
  let f : Idele.finiteUnits K →* finiteUnits K :=
    { toFun := fun x => ⟨mk K x.val, _, x.property, rfl⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
  have hb : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_one]
      intro x hx
      have he : x.val = Idele.ofFinite K (Idele.finPart K x.val) := by
        apply DFunLike.ext
        rintro (v|v)
        · simp
        · rw [Idele.ofFinite_infinite]
          exact (Idele.mem_finiteUnits.mp x.property).2 _
      have h : mk K x.val = 1 := congrArg Subtype.val hx
      rw [he, mk_ofFinite, ← map_one (ofFinite K), (ofFinite_injective K).eq_iff] at h
      exact Subtype.ext (by rw [he, h, map_one]; rfl)
    · rintro ⟨_, x, h, rfl⟩
      exact ⟨⟨x, h⟩, rfl⟩
  have hc : Continuous f := ((mk K).continuous.comp continuous_subtype_val).subtype_mk _
  exact { (MulEquiv.ofBijective f hb),
          (Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed hc hc.isClosedMap with }

@[simp] theorem finiteUnitsEquiv_val (x : Idele.finiteUnits K) :
    (finiteUnitsEquiv K x).val = mk K x.val := by rfl

instance : TotallyDisconnectedSpace (finiteUnits K) :=
  (finiteUnitsEquiv K).toHomeomorph.totallyDisconnectedSpace

instance : TotallyDisconnectedSpace (modOne ℚ) := by
  rw [modOne_rat]
  infer_instance

end IdeleClass
end OAI.NumberTheory.Langlands
