module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.HeckeFront.Place
public import OAI.NumberTheory.Langlands.AdeleBasic

/-!
# Mapping to Mathlib adeles
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.HeckeFront

open Langlands

open _root_.NumberField IsDedekindDomain

variable (K : Type) [Field K] [NumberField K]
open Filter

private theorem tendstoFinite : Tendsto (@Place.finite K _ _) cofinite cofinite :=
  Function.Injective.tendsto_cofinite fun _ _ => Place.finite.inj

private theorem goes :
    ∀ᶠ v : FinPlace K in cofinite, Set.MapsTo (fin v)
      (v.toPlace.ring : Set v.Comp) (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
  .of_forall fun v _ => fin_integer v

def toFinite : Adele K →+* FiniteAdeleRing (𝓞 K) K :=
  RestrictedProduct.mapAlongRingHom _ _ Place.finite (tendstoFinite K)
    (fun v => (fin v).toRingHom) (goes K)

theorem continuous_toFinite : Continuous (toFinite K) :=
  RestrictedProduct.mapAlong_continuous Place.Comp _ Place.finite (tendstoFinite K)
    (fun v => fin v) (goes K) continuous_fin

def toInfinite : Adele K →+* InfiniteAdeleRing K :=
  RingHom.pi fun v => (arch v).toRingHom.comp (Adele.eval v.toPlace).toRingHom

theorem continuous_toInfinite : Continuous (toInfinite K) :=
  continuous_pi fun v => (continuous_arch v).comp (Adele.continuous_eval v.toPlace)

/-- Map to Mathlib adeles. -/
def adele : Adele K →+* AdeleRing (𝓞 K) K :=
  (toInfinite K).prod (toFinite K)

theorem continuous_adele : Continuous (adele K) :=
  (continuous_toInfinite K).prodMk (continuous_toFinite K)

/-- Map to Mathlib ideles. -/
def idele : Idele K →ₜ* (AdeleRing (𝓞 K) K)ˣ where
  __ := Units.map (adele K)
  continuous_toFun := Units.continuous_map (continuous_adele K)

theorem principal (x : Kˣ) :
    idele K (Idele.principal K x) = Units.map (algebraMap K (AdeleRing (𝓞 K) K)) x := by
  refine Units.ext (Prod.ext (funext fun v => ?_) (FiniteAdeleRing.ext _ fun v => ?_))
  · exact arch_alg v x
  · exact fin_alg v x

variable {K}

/-- Map on finite local units. -/
@[expose] def unit (v : FinPlace K) : v.Compˣ ≃* (v.adicCompletion K)ˣ :=
  Units.mapEquiv (fin v).toMulEquiv

/-- Finite singleton. -/
def put (v : FinPlace K) (x : (v.adicCompletion K)ˣ) : (AdeleRing (𝓞 K) K)ˣ :=
  idele K (Idele.single v.toPlace ((unit v).symm x))

theorem put_unit (v : FinPlace K) (x : v.Compˣ) :
    put v (unit v x) = idele K (Idele.single v.toPlace x) := by
  rw [put, MulEquiv.symm_apply_apply]

theorem put_spec (v : FinPlace K) (x : (v.adicCompletion K)ˣ) :
    (put v x).val.1 = 1 ∧ (put v x).val.2 v = x ∧ ∀ w, w ≠ v → (put v x).val.2 w = 1 := by
  obtain ⟨y, rfl⟩ := (unit v).surjective x
  rw [put_unit]
  refine ⟨funext fun w => ?_, ?_, fun w h => ?_⟩
  · change arch w (Idele.single v.toPlace y w.toPlace).val = 1
    rw [Idele.single_of_ne (by nofun), Units.val_one, map_one]
  · change fin v (Idele.single v.toPlace y v.toPlace).val = fin v y
    rw [Idele.single_same]
  · let w : FinPlace K := w
    change fin w (Idele.single v.toPlace y w.toPlace).val = 1
    rw [Idele.single_of_ne (by exact fun h' => h (Place.finite.inj h')), Units.val_one, map_one]

end OAI.NumberTheory.Langlands.HeckeLFunctions.HeckeFront
