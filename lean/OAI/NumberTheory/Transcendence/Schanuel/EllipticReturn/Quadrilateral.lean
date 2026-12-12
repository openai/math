module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.CayleyBasis
public import OAI.NumberTheory.Transcendence.Schanuel.Return.GaussianGL

/-!
# Quadrilaterals of elliptic return maps

The four tests compare a direct path with a path through a third point
and add an edge returning to the starting point. An initial state
compatible with each edge is fixed by the composite.
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

open Return Filter CAT
open scoped MatrixGroups Topology

/-- Shift a brush to rotor coordinates. -/
def rotorRotation (b : BoundaryRotation Deck) : BoundaryRotation GaussianGL where
  a := b.a
  g := fun z => cayley (b.g z)
  finite := (b.finite.image cayley).subset (by rintro _ ⟨z, rfl⟩; exact ⟨_, ⟨z, rfl⟩, rfl⟩)
  locally z h := (b.locally z h).mono fun _ => congrArg cayley

@[simp] lemma rotorRotation_a (b : BoundaryRotation Deck) : (rotorRotation b).a = b.a := rfl
@[simp] lemma rotorRotation_g (b : BoundaryRotation Deck) (z : Circle) :
    (rotorRotation b).g z = cayley (b.g z) := rfl

lemma rotorRotation_run {X : Type*} [MetricSpace X] [Space X] [WSpace X]
    (b : BoundaryRotation Deck) (act : GaussianGL → X → X) (x : X) :
    (rotorRotation b).run act x = b.run (fun g => act (cayley g)) x := rfl

variable {ι : Type*}

def arcTree (p : ι → BoundaryRotation Deck) : RotationTree ι GaussianGL :=
  .brush (fun i => rotorRotation (p i))

/-- Direct path, leg 1, leg 2, and back. -/
def quad (p q r t : ι → BoundaryRotation Deck) : RotationTree ι GaussianGL :=
  (arcTree t).comp ((arcTree p).mix ((arcTree r).comp (arcTree q)) (fun _ => halfTime))

/-- An internal family of tile returns between two points in the compact region. -/
def Arc (U : Ultrafilter ι) (S : Set SL(2, ℤ)) (H Y δ : ι → ℝ)
    (a b : ι → CompactRegion) (p : ι → BoundaryRotation Deck) : Prop :=
  ∀ᶠ i in U, Nonempty (TileReturn S (H i) (Y i) (δ i) (a i) (b i) (p i))

def FitsAt (U : Ultrafilter ι) (s : RotationTree ι GaussianGL → Prop)
    (S : Set SL(2, ℤ)) (H Y δ : ι → ℝ) : Prop :=
  ∀ (a b : ι → CompactRegion) (p q r t : ι → BoundaryRotation Deck),
    Arc U S H Y δ (fun _ => regionI) b p →
    Arc U S H Y δ (fun _ => regionI) a q →
    Arc U S H Y δ a b r →
    Arc U S H Y δ b (fun _ => regionI) t →
    s (quad p q r t)

def Fits (U : Ultrafilter ι) (s : RotationTree ι GaussianGL → Prop) : Prop :=
  ∀ (S : Set SL(2, ℤ)), S.Finite → 1 ∈ S →
  ∃ H Y : ι → ℝ, Tendsto H U atTop ∧ Tendsto (fun i => Y i / H i) U atTop ∧
    ∀ δ : ι → ℝ, (∀ i, 0 < δ i) → Tendsto δ U (𝓝 0) → FitsAt U s S H Y δ

variable {X : Type*} [MetricSpace X] [Space X] [WSpace X]

lemma arcTree_run (p : ι → BoundaryRotation Deck) (i : ι) (act : GaussianGL → X → X) (x : X) :
    (arcTree p).run i act x = (p i).run (fun g => act (cayley g)) x := by
  rw [arcTree, RotationTree.brush_run, rotorRotation_run]

lemma limited_arcTree (ok : (ι → GaussianGL) → Prop) (p : ι → BoundaryRotation Deck) :
    (arcTree p).Limited ok ↔ ∀ z : ι → Circle, ok (fun i => cayley ((p i).g (z i))) := by
  rw [arcTree, RotationTree.limited_brush]; rfl

lemma quad_run (p q r t : ι → BoundaryRotation Deck) (i : ι) (act : GaussianGL → X → X) (x : X) :
    (quad p q r t).run i act x =
    let f := fun g : Deck => act (cayley g)
    (t i).run f (chord ((p i).run f x) ((r i).run f ((q i).run f x)) halfTime) := by
  simp only [quad, RotationTree.comp_run, RotationTree.mix_run, arcTree_run]

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
