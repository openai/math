module

public import OAI.NumberTheory.Langlands.Place.IsFiber
public import OAI.NumberTheory.Langlands.PlacesGalois
public import OAI.NumberTheory.Langlands.MapBar
public import OAI.NumberTheory.Langlands.LocalWeil.LocalMap
public import OAI.RepresentationTheory.Langlands.MackeyCondition.Mackey

import OAI.NumberTheory.Langlands.PlacesMackey
import OAI.RepresentationTheory.Langlands.MackeyCondition.MackeyPullback

/-!
# Mackey condition for restricting Galois parameters to local Weil groups
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Place

open RepresentationTheory.Langlands

open LocalWeil

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

/-- Composite local Weil → absolute Galois. -/
def galWeil (v : Place F) : LocalWeil v.Comp →ₜ* AbsGal F :=
  v.loc.galMap.comp (toGalois _)

/-- Weil map over the chosen closure hom. -/
def mapWeil {v : Place F} {w : Place E} (f : F →+* E) (h : w.restrict f = v) :
    LocalWeil w.Comp →ₜ* LocalWeil v.Comp :=
  LocalWeil.map _ (mapBar_isometry f h).continuous

lemma IsFiber.mackey_galWeil {v : Place F} (f : ClosureHom F E) {ι : Type}
    {w : ι → Place E} (h : IsFiber v f.base w) :
    ∃ r, MackeyCondition f.galMap.toMonoidHom v.galWeil.toMonoidHom
      (fun i ↦ (w i).galWeil.toMonoidHom)
      (fun i ↦ (mapWeil _ (h.restrict i)).toMonoidHom) r := by
  let b i := mapBar _ (h.restrict i)
  have hc i : Continuous (b i).base := (mapBar_isometry _ (h.restrict i)).continuous
  choose r hr using fun i ↦ exists_isLocRep f v (w i) (h.restrict i) (b i) rfl
  refine ⟨r, ?_⟩
  exact (mackey f v w h.injective h.surjective b hc r hr).pullback_dense
    (u := (toGalois _).toMonoidHom)
    (v := fun i ↦ (toGalois (w i).Comp).toMonoidHom)
    (b' := fun i ↦ (mapWeil _ (h.restrict i)).toMonoidHom)
    (fun i ↦ toGalois_map _ _)
    (fun i ↦ map_pullback _ _)
    (denseRange_toGalois _)
    (fun i ↦ (b i).isOpen_range (mapBar_finite ..))

end OAI.NumberTheory.Langlands.Place
