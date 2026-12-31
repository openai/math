module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FlatArc
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneAct

/-!
# Sites for the sampler

An abstraction to allow a contact wall with a central string and an
additional satellite string. Worlds describe site sets, realization by
frames and vector coordinates, and allowed families of sites over analytic
curves/affinoids.
-/

@[expose] public section
noncomputable section

open OAI.AlgebraicGeometry.Langlands

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

variable {G : Ground}

namespace FieldOver

variable (F : FieldOver G)

abbrev Vec (σ : Type) := σ → unitBall F.K

abbrev FlatVec (σ : Type) (A : Type) [NormedCommRing A] [NormedAlgebra F.K A]
    [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A] :=
  σ → unitBall (Ban F.K A)

variable {F} {σ : Type} {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

/-- Reducing to a constant. -/
def FlatVec.Still (w : F.FlatVec σ A) : Prop :=
  ∀ i, ∃ a : F.K, ‖(w i : Ban F.K A) - algebraMap _ (Ban F.K A) a‖ < 1

def FlatVec.atPt (w : F.FlatVec σ A) (z : A →ₐ[F.K] F.K) : F.Vec σ :=
  fun i => ⟨Ban.eval z (w i), (Ban.norm_eval_le _ _).trans (w i).property⟩

end FieldOver

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Wall

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

structure World (C : Scene S F) (σ X : Type) where
  strings : X → C.Strings
  has : C.Framed → F.Vec σ → X → Prop
  near : ℝ → X → X → Prop
  allows {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A] :
    ((A →ₐ[F.K] F.K) → X) → Prop

namespace World
variable {C : Scene S F} {σ X : Type} (W : World C σ X)

def ball (x : X) (s : ℝ) : Set X := { y | W.near s x y }

/-- Structural properties on sites. -/
structure Valid [MulAction R.JAll X] : Prop where
  equiv (s) : Equivalence (W.near s)
  mono {s t x y} : W.near t x y → s ≤ t → W.near s x y
  smul {s x y} : W.near s x y → ∀ j : R.JAll, W.near s (j • x) (j • y)
  has_smul {f w x} : W.has f w x → ∀ j : R.JAll, W.has (j • f) w (j • x)
  eq {f w x} : W.has f w x → W.strings x = f.strings
  reframe {f w x} : W.has f w x →
    ∀ g : C.Framed, g.strings = f.strings → ∃ v, W.has g v x
  through {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
      {a : C.FlatArc A} {w : F.FlatVec σ A} (hw : w.Still) {z x}
      (hx : W.has (a.eval z) (w.atPt z) x) :
    ∃ g, W.allows g ∧ g z = x ∧ ∀ y, W.has (a.eval y) (w.atPt y) (g y)


def plain (C : Scene S F) : World C Empty C.Strings where
  strings := id
  has f _ x := x = f.strings
  near s := C.Near (.const s)
  allows _ := True

lemma plain_valid : (plain C).Valid where
  equiv s := ⟨fun _ => Scene.Near.refl _ _, Scene.Near.symm, Scene.Near.trans⟩
  mono h le := Scene.Near.mono h (Shape.Depths.const_mono le)
  smul := Scene.Near.smul
  has_smul h j := (congrArg (j • ·) h).trans (Scene.Framed.strings_smul ..).symm
  eq h := h
  reframe h _ e := ⟨fun i => i.elim, h.trans e.symm⟩
  through := by
    intro _ _ _ _ _ _ _ a _ _ _ _ h
    exact ⟨a.strings,trivial,Eq.symm h,fun _ => rfl⟩

end World
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
