module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Path
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dock

/-!
# Pole-controlled paths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open AlgebraicGeometry.Langlands

open Shape

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}

namespace MerTune

/-- The frame at the tail of a panel. -/
def tail (u : C.MerTune Q) (i : S.Panel) :
    Gauge ((S.profile i.1).size i.2) ((S.profile i.1).Factors i.2) Q.MF :=
  (u i.1).prev i.2 * Gauge.map (algebraMap Q.WB Q.MF) ((u i.1).data.before i.2)

def Attached (u : C.MerTune Q) (i : R.I) (d : Dock R.n R.E Q) : Prop :=
  d.start = Coset.mk Q.WB (u.close i)

/-- Normalized frames with pole bound `b`, including docks of length at most `N`.
No condition on the closing frame. -/
structure Harbor (u : C.MerTune Q) (b : ℝ) (N : ℕ) : Prop where
  nonneg : 0 ≤ b
  balanced (i) : (u.tail i).Balanced
  pole (i) : (u.tail i).Pole b
  dock (i) : ∃ d : Dock R.n R.E Q, u.Attached i d ∧ d.Pole b ∧ d.len ≤ N

lemma Harbor.mono {u : C.MerTune Q} {b c N M}
    (h : u.Harbor b N) (h₁ : b ≤ c) (h₂ : N ≤ M) :
    u.Harbor c M :=
  ⟨h.nonneg.trans h₁, h.balanced, fun i => (h.pole i).mono h₁, fun i =>
    (h.dock i).imp fun _ k => ⟨k.1, fun j => (k.2.1 j).mono h₁, k.2.2.trans h₂⟩⟩

/-- Through-`δ` closeness of meromorphic tunes including tag closeness. -/
structure Agrees {C' : Scene S F} (u : C.MerTune Q) (v : C'.MerTune Q) (δ : ℝ) : Prop where
  tag (i) : ‖(C.tag i).mer - (C'.tag i).mer‖ ≤ Real.exp (-δ)
  before (i j) : ((u i).data.before j).Agrees ((v i).data.before j) δ
  last (i) : (u i).data.last.Agrees (v i).data.last δ
  close (i) : (u.close i).Agrees (v.close i) δ
  tail (i) : (u.tail i).Agrees (v.tail i) δ

end MerTune

variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

abbrev Path.Harbor (x : C.Path A) (b : ℝ) (N : ℕ) := x.tune.Harbor b N

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
