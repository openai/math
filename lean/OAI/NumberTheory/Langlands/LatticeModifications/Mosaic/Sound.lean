module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Closed
public import OAI.NumberTheory.Langlands.AG.PennonBasic
public import OAI.NumberTheory.Langlands.AG.QC.Incidence
import OAI.NumberTheory.Langlands.AG.DSpace.DPull
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Sextant directions and the soundness condition
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} {X : Space k} {A B : CommAlgCat.{0} k}

namespace Mosaic

open QC Pennon

variable (p k) (a : Mosaic w)

/-- Space of candidate directions. -/
abbrev bearings := Pennon (a.sextant p k)

abbrev overChart := π (a.sextant p k)

abbrev inset := Pennon ((QC.pull (a.tileChain p k)).obj (a.sextant p k))

abbrev window : a.inset p k ⟶ a.bearings p k := Pennon.pull _ _

lemma window_pb : IsPullback (a.window p k) (π _) (a.overChart p k) (a.tileChain p k) :=
  (pennonD (a.sextant p k)).pull_square _

instance window_mono : Mono (a.window p k) :=
  (a.window_pb p k).mono_fst_of_mono

variable [Finite E]

abbrev soundingSection := (a.heading p k).pull (a.overChart p k)

def aligned :
    Incidence (X := a.bearings p k)
      (fun x => ∃ u : x.2.sub, u.val = (a.heading p k).eval x.1) :=
  have si : SplitIncl (incl (a.sextant p k)) := fun _ => split _
  Classical.choice (si.incidence_sec ((a.sextant_bundle p k).pull _) (a.soundingSection p k))

variable [Grass.API]

lemma plumbs : SplitIncl (a.plumb p k) := fun _ => a.plumb_split

def temper :
    Incidence (X := a.inset p k)
      (fun x => ∀ v : x.2.sub, ∃ u, (a.plumb p k).app x.1 u = v.val) :=
  Classical.choice (((a.plumbs p k).pull (π _)).incidence
    (((a.sextant_bundle p k).pull _).pull _) (flag _).isLine.isBundle (incl _))

/-- Allowed directions above the tile. -/
def within : Set (a.bearings p k).Pt :=
  ptMap (a.window p k) '' (a.temper p k).set

lemma within_closed : IsClosed (a.within p k) :=
  ((a.tile_closed p k).base (a.window_pb p k).flip).universallyClosed.isClosedMap _
    (a.temper p k).closed

lemma within_window (x : (a.inset p k).Pt) :
    ptMap (a.window p k) x ∈ a.within p k ↔ x ∈ (a.temper p k).set :=
  (injective_ptMap _).mem_set_image

/-- Aligned directions; over the tile, required to be tempered. -/
def sound : Set (a.bearings p k).Pt :=
  (a.aligned p k).set ∩ ((a.soundingSection p k).nonvanishing ∪ a.within p k)

lemma tempered_of_sound {x : (a.inset p k).Pt} (h : ptMap (a.window p k) x ∈ a.sound p k) :
    x ∈ (a.temper p k).set := by
  rcases h.2 with h|h
  · have hx : ptMap (a.window p k) x ∈ (a.soundingSection p k).zeroSet := by
      rw [soundingSection,Sec.zeroSet_pull,← a.tile_zeroSet p k,Set.mem_preimage,← ptMap_comp,
        (a.window_pb p k).w,ptMap_comp]
      exact ⟨_,rfl⟩
    rw [Sec.zeroSet_eq] at hx
    exact (hx h).elim
  · exact (a.within_window p k x).mp h

variable {p k} {K : Type} [Field K] [Algebra k K] [PerfectRing K p]

def FitsSound (x : a.bearings p k (CommAlgCat.of k K)) : Prop :=
  (a.heading p k).eval x.1 ∈ x.2.sub ∧
    (a.Hits x.1 → ∀ t ∈ x.2.sub, a.Low x.1 t)

lemma fits_sound (x : a.bearings p k (CommAlgCat.of k K)) :
    point x ⊥ ∈ a.sound p k ↔ a.FitsSound x := by
  constructor
  · intro h
    obtain ⟨u,e⟩ := (a.aligned p k).iff x (fun q => Subsingleton.elim (α := PrimeSpectrum _) q ⊥ ▸ h.1)
    refine ⟨by rw [← e]; exact u.2, fun hx t ht => ?_⟩
    let z : a.inset p k _ := ⟨⟨x.1,hx⟩,x.2⟩
    exact (a.low_iff_plumb z.1 _).mpr ((a.temper p k).iff z (fun q =>
      a.tempered_of_sound p k (by rw [ptMap_point,Subsingleton.elim q ⊥]; exact h)) ⟨t,ht⟩)
  · rintro ⟨h,h'⟩
    refine ⟨(a.aligned p k).le x ⟨⟨_,h⟩,rfl⟩ _,?_⟩
    by_cases hx : a.Hits x.1
    · let z : a.inset p k _ := ⟨⟨x.1,hx⟩,x.2⟩
      exact Or.inr ⟨point z ⊥,(a.temper p k).le z
        (fun v => (a.low_iff_plumb z.1 _).mp (h' hx _ v.2)) _,ptMap_point ..⟩
    · exact Or.inl (((a.soundingSection p k).nonvanishing_field x).mpr
        (fun e => hx ((a.hits_iff_heading _).mpr e)))

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
