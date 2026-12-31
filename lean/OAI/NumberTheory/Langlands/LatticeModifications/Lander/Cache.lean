module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Hotel
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainVolume
public import OAI.NumberTheory.Langlands.LatticeModifications.Perennial
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Weft

/-!
# A compact fit-belt caches all nearby color volumes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Lander
open Filter Supply Costume
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}

open Vacuum

variable {f g : Face} {t : Terrain l y}

lemma volume_white (h : Terrain.Legal f t) (s : g ⊆ f)
    (w) (hw : g.White w) (i) (hi : i ∈ g.slots) :
    0 < t.volume f i (restrict (fun j => (w j : ℝ)) i) := by
  apply h.volume_pos
  constructor
  · intro j
    dsimp only [restrict]
    split
    · exact Rat.cast_nonneg.mpr (hw.nonneg _)
    · exact le_rfl
  · intro neg
    obtain ⟨k,hk⟩ := hw.positive i hi
    have ik : (i,k) ∈ g := by
      by_contra n
      exact hk.ne' (hw.supports _ n)
    have := neg ⟨_,s ik⟩
    exact hk.not_ge (by simpa [restrict] using this)

variable {D : Set (Terrain l y)}

def swatches (f : Face) (D : Set (Terrain l y)) := (fun t => t.palette f) '' D

lemma compact_swatches (h : Terrain.FitBelt f D) : CompactSpace (swatches f D) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.mpr ?_⟩
  intro u _
  choose T hT eq using fun i : swatches f D => i.property
  obtain ⟨x,hx,c⟩ := h.limit (T := T) (U := ⟨u⟩) (.of_forall hT)
  refine ⟨⟨_,x,hx,rfl⟩,trivial,tendsto_id'.mp (tendsto_subtype_rng.mpr ?_)⟩
  exact c.palette.congr eq

def reel (h : Terrain.FitBelt f D) (cen : swatches f D) : Album where
  Θ := swatches f D
  compact := compact_swatches h
  vol z := S.clock.canvas f z
  continuous s := by
    have w : Continuous (fun x : (swatches f D) × (Col → ℝ) => (x.1.val,x.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have h := (S.clock.continuous_canvas f s).comp w
    dsimp only [Function.comp_def] at h
    exact h
  center := cen

lemma reel_ripe (h : Terrain.FitBelt f D) (cen : swatches f D) (s : g ⊆ f) :
    Ripe (reel h cen) g := by
  rintro ⟨_,x,hx,rfl⟩
  exact volume_white (h.fits hx).legal s

lemma cache {Pch : Legend.Patch l} (p : Pch.Perennial) (h : Terrain.Fits f t) :
    ∃ (L : Set (Terrain l y)) (V : Album),
      Terrain.NearFit f t L ∧ Terrain.Weft f L ∧ Pch.Covers f L ∧
      (∀ {g}, g ⊆ f → Ripe V g) ∧
      (∀ x ∈ L, ∃ θ, V.vol θ = x.volume f) := by
  obtain ⟨D,b,color⟩ := Terrain.near_colors h
  obtain ⟨E,cov,near⟩ := p.near h
  let cen : swatches f D := ⟨_,t,color.mem h,rfl⟩
  refine ⟨_,reel b cen,color.and near,⟨_,b.belt,fun x hx =>
    ⟨_,hx.1,rfl,rfl⟩⟩,?_,reel_ripe b cen,?_⟩
  · intro Z sub ne
    obtain ⟨ι,fin,σ,G,g⟩ := cov Z sub ne
    exact ⟨ι,fin,σ,G,fun x hx => g x hx.2⟩
  · exact fun x hx => ⟨⟨_,_,hx.1,rfl⟩,rfl⟩

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
