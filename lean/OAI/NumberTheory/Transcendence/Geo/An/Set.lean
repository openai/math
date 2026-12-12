module

public import OAI.NumberTheory.Transcendence.Geo.An.Arrow
public import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-! # Analytic fibers of subsets
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.SFT

open Set Topology

variable {S : Scheme.{0}} {X Y : SFT S} (s : S.pt ℂ)

/-- Analytic fiber of a subset. -/
def anSet (X : SFT S) (s : S.pt ℂ) (B : Set X.X) : Set (X.pt s) :=
  (fun x => x.1.support) ⁻¹' B

lemma mem_anSet (B : Set X.X) (x : X.pt s) :
    x ∈ X.anSet s B ↔ x.1.support ∈ B := Iff.rfl

lemma anSet_mono : Monotone (X.anSet s) := fun _ _ h => preimage_mono h

lemma isClosed_anSet {B : Set X.X} (h : IsClosed B) : IsClosed (X.anSet s B) :=
  h.preimage (Scheme.pt.continuous_support.comp continuous_subtype_val)

lemma isOpen_anSet {B : Set X.X} (h : IsOpen B) : IsOpen (X.anSet s B) :=
  h.preimage (Scheme.pt.continuous_support.comp continuous_subtype_val)

namespace Hom

lemma support_an (f : X ⟶ Y) (x : X.pt s) :
    (f.an s x).1.support = f.hom x.1.support := rfl

lemma preimage_anSet (f : X ⟶ Y) (B : Set Y.X) :
    f.an s ⁻¹' Y.anSet s B = X.anSet s (f.hom ⁻¹' B) := rfl

lemma mapsTo_anSet (f : X ⟶ Y) {A : Set X.X} {B : Set Y.X} (h : MapsTo f.hom A B) :
    MapsTo (f.an s) (X.anSet s A) (Y.anSet s B) :=
  fun _ hx => h hx

lemma range_an (f : X ⟶ Y) [SurjectiveOnStalks f.hom] :
    range (f.an s) = Y.anSet s (range f.hom) :=
  Set.ext fun y => f.mem_range_analytic_pt y

lemma range_an_eq (f : X ⟶ Y) [SurjectiveOnStalks f.hom]
    {B : Set Y.X} (h : range f.hom = B) :
    range (f.an s) = Y.anSet s B := by rw [range_an, h]

lemma isEmbedding_an (f : X ⟶ Y) [IsPreimmersion f.hom] : IsEmbedding (f.an s) :=
  f.isEmbedding_pt s

lemma isOpenEmbedding_an (f : X ⟶ Y) [IsOpenImmersion f.hom] : IsOpenEmbedding (f.an s) :=
  f.isOpenEmbedding_pt s

lemma isClosedEmbedding_an (f : X ⟶ Y) [IsClosedImmersion f.hom] :
    IsClosedEmbedding (f.an s) :=
  f.isClosedEmbedding_pt s

end Hom

end AlgebraicGeometry.SFT
