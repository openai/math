module

public import OAI.NumberTheory.Langlands.Place.Map
public import OAI.NumberTheory.Langlands.RingHom.IsGalois.GalRestrict
import OAI.NumberTheory.Langlands.RingHom.Gal.Aut

/-! Local-global automorphism correspondence. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Place

open Langlands

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {f : K →+* L} {v : Place K} {w : Place L} (hf : f.IsGalois) (h : w.restrict f = v)

/-- Local lift of an automorphism stabilizing the place (needn't be Galois). -/
def liftGal (σ : f.Gal) (hs : w.restrict σ.toRingHom = w) : (map f h).Gal :=
  .mk _ (congr σ.toRingEquiv hs) (by
    intro x
    change map σ.toRingHom hs (map f h x) = _
    refine v.comp_ext ((continuous_map _ hs).comp (continuous_map f h))
      (continuous_map f h) (fun _ => ?_) x
    rw [Function.comp_apply, map_algebraMap, map_algebraMap, RingHom.Gal.toRingHom_apply,
      RingHom.Gal.fix])

lemma liftGal_apply (σ : f.Gal) (hs : w.restrict σ.toRingHom = w) (x : w.Comp) :
    liftGal h σ hs x = map σ.toRingHom hs x := by rfl

lemma liftGal_algebraMap (σ : f.Gal) (hs : w.restrict σ.toRingHom = w) (x) :
    liftGal h σ hs (algebraMap L _ x) = algebraMap L _ (σ x) :=
  map_algebraMap _ hs _

/-- Restriction of local to global, landing in the decomposition group. -/
def decompGal (hf : f.IsGalois) (h : w.restrict f = v) :
    (map f h).Gal →* f.Gal :=
  hf.restrict _ _ _ (RingHom.ext (fun x => (map_algebraMap _ h x).symm))

lemma algebraMap_decompGal (t : (map f h).Gal) (x) :
    algebraMap L w.Comp (decompGal hf h t x) = t (algebraMap L _ x) :=
  hf.map_restrict _ _ _ _ t x

lemma decompGal_injective : Function.Injective (decompGal hf h) := by
  intro s t e
  ext x
  exact w.comp_ext (s.continuous_local (continuous_map ..))
    (t.continuous_local (continuous_map ..))
    (fun y => by rw [← algebraMap_decompGal hf, ← algebraMap_decompGal hf h t, e]) x

lemma restrict_decompGal (t : (map f h).Gal) :
    w.restrict (decompGal hf h t).toRingHom = w := by
  refine ext (fun x => ?_)
  rw [abv_restrict, RingHom.Gal.toRingHom_apply, ← w.norm_algebraMap, algebraMap_decompGal,
    (t.isometry_local (continuous_map ..)).norm_map_of_map_zero (map_zero _),
    w.norm_algebraMap]

@[simp] lemma decompGal_liftGal (σ : f.Gal) (hs : w.restrict σ.toRingHom = w) :
    decompGal hf h (liftGal h σ hs) = σ := by
  ext x
  apply (algebraMap L w.Comp).injective
  rw [algebraMap_decompGal, liftGal_algebraMap]

@[simp] lemma liftGal_decompGal (t : (map f h).Gal) :
    liftGal h _ (restrict_decompGal hf h t) = t :=
  decompGal_injective hf h (decompGal_liftGal ..)

lemma mem_range_decompGal (σ : f.Gal) :
    σ ∈ (decompGal hf h).range ↔ w.restrict σ.toRingHom = w := by
  constructor
  · rintro ⟨t, rfl⟩; exact restrict_decompGal hf h t
  · exact fun hs => ⟨_, decompGal_liftGal hf h σ hs⟩

end OAI.NumberTheory.Langlands.Place
