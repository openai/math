module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.EvalReg
public import OAI.NumberTheory.Langlands.Backdrop

/-!
# Following a meromorphic background
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt Scene Shape

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {D : CFF.FunctionField R.k} {T U : Finset D.Places}
  {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

namespace Scene.MerTune

/-- Meromorphic realization of a (bounded) rational Witt frame. -/
structure Reads {Q : Osc F} (u : (residual S F).MerTune Q) (s : S.Score Q.B) : Prop where
  data : Matrices.map WB.witt u.data = s.data
  close (i) : ∃ g : Gauge R.n R.E (Witt.Bounded R.p Q.B),
    Gauge.map Witt.Bounded.toLaurent g = s.close i ∧ Gauge.map MF.ofBounded g = u.close i

end Scene.MerTune

namespace Backdrop

/-- Exact background evaluation. -/
def Reading (b : Backdrop S D T) (Γ : CFF.Frame F.K U A) (h : T ⊆ U)
    (u : (residual S F).MerTune (F.perf A)) : Prop :=
  u.Reads (b.main.map (F.evalReg D Γ h).toRingHom)

end Backdrop

variable {C : Scene S F}

/-- Positive-depth agreement, including all data, closing and tail frames. -/
def Scene.MerTune.Follows (u : C.MerTune (F.perf A)) (b : Backdrop S D T)
    (Γ : CFF.Frame F.K U A) (h : T ⊆ U) (δ : ℝ) : Prop :=
  ∃ u₀, b.Reading Γ h u₀ ∧ u.Agrees u₀ δ

abbrev Scene.Path.Follows (x : C.Path A) (b : Backdrop S D T)
    (Γ : CFF.Frame F.K U A) (h : T ⊆ U) (δ : ℝ) : Prop :=
  x.tune.Follows b Γ h δ

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
