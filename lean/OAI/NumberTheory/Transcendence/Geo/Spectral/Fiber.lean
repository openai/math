module

public import OAI.NumberTheory.Transcendence.Geo.TopSite.LocalSlice
public import OAI.NumberTheory.Transcendence.Geo.Spectral.Tower
public import OAI.NumberTheory.Transcendence.Geo.Topos.FiberPresentation

/-!
# Stalk of derived pushforward for spectral spaces

Consider a spectral map `f : X → Y` and a point `p` of `Y`. For bounded below
coefficients, the stalk at `p` of the derived pushforward computes cohomology
on the subspace of `X` over generizations of `p`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Set Topology TopologicalSpace

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace Spectral

/-- Compact open neighborhoods, ordered by reverse inclusion. -/
def CompactNbhd (p : Y) :=
  {U : Opens Y // IsCompact (U : Set Y) ∧ p ∈ U}

namespace CompactNbhd

variable {p : Y}

instance : PartialOrder (CompactNbhd p) :=
  inferInstanceAs (PartialOrder (OrderDual {U : Opens Y // IsCompact (U : Set Y) ∧ p ∈ U}))

abbrev openSet (i : CompactNbhd p) : Opens Y := i.1

theorem le_iff {i j : CompactNbhd p} : i ≤ j ↔ j.openSet ≤ i.openSet := Iff.rfl

variable [SpectralSpace Y]

instance : Nonempty (CompactNbhd p) :=
  ⟨⟨⊤, isCompact_univ, trivial⟩⟩

instance : IsDirectedOrder (CompactNbhd p) where
  directed i j :=
    ⟨⟨i.1 ⊓ j.1, QuasiSeparatedSpace.inter_isCompact _ _ i.1.isOpen i.2.1 j.1.isOpen j.2.1,
        i.2.2, j.2.2⟩,
      le_iff.mpr inf_le_left, le_iff.mpr inf_le_right⟩

theorem cover {U : Opens Y} (hp : p ∈ U) :
    ∃ i : CompactNbhd p, i.openSet ≤ U := by
  obtain ⟨V, ⟨ho,hc⟩, hv, hs⟩ := PrespectralSpace.isTopologicalBasis.mem_nhds_iff.mp
    (U.isOpen.mem_nhds hp)
  exact ⟨⟨⟨V,ho⟩,hc,hv⟩,hs⟩

theorem specializes_iff (y : Y) : y ⤳ p ↔ ∀ i : CompactNbhd p, y ∈ i.openSet := by
  refine ⟨fun h i => h.mem_open i.1.isOpen i.2.2,
    fun h => specializes_iff_forall_open.mpr fun U ho hp => ?_⟩
  obtain ⟨i, hi⟩ := cover (U := ⟨U,ho⟩) hp
  exact hi (h i)

end CompactNbhd

variable (f : Geom (TopSite X) (TopSite Y)) (p : Y)
  (k : Geom (TopSite Z) (TopSite X))
  (τ : (Geom.constPt _ p).Trans (f.comp k))

open TopTower

namespace Fiber

abbrev tower : TopTower (CompactNbhd p) :=
  subspaceTower (fun i => f ⁻¹' (i.openSet : Set Y))
    (fun _ _ h _ hx => (CompactNbhd.le_iff.mp h) hx)
    ⟨k,k.continuous⟩ (fun i z => (τ.app z).specializes.mem_open i.1.isOpen i.2.2)

abbrev base (i : CompactNbhd p) :
    Geom ((tower f p k τ).siteTower.obj i) (TopSite X) :=
  TopSite.map ⟨Subtype.val, continuous_subtype_val⟩

def piece (i : CompactNbhd p) :
    Sh.Piece (base f p k τ i) (f.overSh i.1) (Sh.const _ Unit) where
  app x _ := ⟨x.2⟩
  map := by
    intro V s _
    change ((f.comp (base f p k τ i)).over _).Good _
    exact TopSite.over_good _ _ _

theorem total_bijective (i : CompactNbhd p) :
    Function.Bijective (piece f p k τ i).total := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x,⟨⟩⟩ ⟨x',⟨⟩⟩ h
    have : x = x' := Subtype.ext (congrArg Sigma.fst h)
    subst x'; rfl
  · rintro ⟨x, ⟨hx⟩⟩
    exact ⟨⟨⟨x,hx⟩,()⟩, rfl⟩

theorem isOpenEmbedding (i : CompactNbhd p) :
    IsOpenEmbedding (base f p k τ i) :=
  (i.openSet.isOpen.preimage f.continuous).isOpenEmbedding_subtypeVal

variable [SpectralSpace Y]

@[implicit_reducible]
def presentation : (tower f p k τ).siteTower.FiberPresentation f p k τ where
  base := base f p k τ
  step _ := TopSite.geom_ext fun _ => rfl
  proj _ := TopSite.geom_ext fun _ => rfl
  U i := i.1
  t i := ⟨i.2.2⟩
  cover U x := by
    obtain ⟨i, hi⟩ := CompactNbhd.cover x.down
    exact ⟨i, hi.hom, rfl⟩
  piece := piece f p k τ
  compat_proj _ _ := rfl
  compat_step h := ⟨(CompactNbhd.le_iff.mp h).hom, rfl, fun _ => rfl⟩

variable [SpectralSpace X]

theorem limit (hf : IsSpectralMap f)
    (he : IsEmbedding k) (hr : ∀ x, f x ⤳ p → x ∈ range k) :
    (tower f p k τ).IsSpectralLimit :=
  subspaceTower_limit _ _ _ _ (fun i =>
    (isPatchClosed_of_isOpen i.1.isOpen i.2.1).preimage hf)
    he (fun x hx => hr x ((CompactNbhd.specializes_iff _).mpr hx))

end Fiber
end Spectral

namespace CxSh.Arrow

universe a b

variable [SpectralSpace X] [SpectralSpace Y]
  {A : CxSh.{0,a} (TopSite X)} {B : CxSh.{0,b} (TopSite Z)}

open Spectral.Fiber

/-- Suppose that `Z` embeds into `X` over exactly the generizations of `p`,
and that bounded below coefficients correspond up to quasi-isomorphism.
Then the canonical restriction to the fiber is a quasi-isomorphism. -/
theorem qiso_RpushFiber_spectral [SiteTower.Continuity.{0,0,0,a,b}]
    [TopSite.LocalSlice.{a,a}]
    (u : A.Arrow B) (f : Geom (TopSite X) (TopSite Y)) (hf : IsSpectralMap f)
    (p : Y) (τ : (Geom.constPt _ p).Trans (f.comp u.base))
    (he : IsEmbedding u.base) (hr : ∀ x, f x ⤳ p → x ∈ range u.base)
    (ha : A.BoundedBelow) (hb : B.BoundedBelow) (hu : u.Qiso) :
    (u.RpushFiber f p τ).Qiso := by
  refine (presentation f p u.base τ).RpushFiber_qiso (T := (tower f p u.base τ).siteTower) u
    (SiteTower.Continuity.continuous (limit f p u.base τ hf he hr).coherent) ha hb hu fun i => ?_
  refine Cx.Hom.qiso_of_bijective _ ?_
  exact TopSite.LocalSlice.onCochains _
    (isOpenEmbedding f p u.base τ i).isLocalHomeomorph (Geom.isPull_pullCxArrow _ _) _
    (total_bijective f p u.base τ i)

end CxSh.Arrow
end OAI.NumberTheory.Transcendence
