module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Drizzle

/-!
# Horizontal and vertical renewal for mixed awards
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open ArithmeticIntersections ED HeckeLFunctions Align
open scoped InnerProductSpace PTensor
open Filter

variable [Division] [HaveHeightSpectrum]
variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
open Schatten
attribute [local instance low] InnerProductSpace.complexToReal
open Topology

@[expose] public section

variable {d e ι : Type} [Fintype d] [Fintype e] [Fintype ι]

/-- Slot aiming defect on a mark. -/
def pulse (L : T.Level) (f : Profile L.K) (u : L.harmonic) : ℝ :=
  ‖u‖^2 * (f.moment / f.mass) + ‖u‖^2 -
    2 * ⟪u, f.mass⁻¹ • f.mean L.heightRep u⟫_ℝ

/-- Horizontal approximants with matching marks. -/
structure Cantus (v : ι → (lie q).harmonic) (y : ι → e → GaussRat)
    (G : ℕ → Diagram e (lie q).H.B)
    (V : ℕ → ι → (lie q).harmonic) : Prop where
  horizontal n : (lie q).hScalar.Horizontal (G n)
  rank n : brank (G n 0) = 1
  hits n : Hits ((lie q).realDiagram (G n)) y (V n)
  vec i : Tendsto (fun n => V n i) atTop (𝓝 (v i))
  chord i j : Tendsto (fun n =>
    gram ((lie q).realDiagram (G n)) (nc (y i)) (nc (y j))) atTop
      (𝓝 ⟪v j,v i⟫_ℂ)
  skew i j : Tendsto (fun n =>
    B.heightScalar.homega ((lie q).realDiagram (G n)) (nc (y i)) (nc (y j))) atTop
      (𝓝 ((lie q).harmonic.quat.omega (v i) (v j)))

/-- Vertical renewal with matching marks. -/
structure Rhythm (l : t.Label q.G) (u : ι → (lie q).harmonic) (x : ι → d → GaussRat)
    (F : Parade B.P r q.G d) : Prop where
  valid : F.Valid l (T.motion q) B.heightScalar
  grows : ∃ V, Width.Positive V ∧ 0 < F.shift V
  hears : Hears l F x u
  chord {w} : 0 < w → ∀ i j,
    vgram (F.domain w) (F.T w) (nc (x i)) (nc (x j)) = ⟪u j,u i⟫_ℂ
  skew {w} : 0 < w → ∀ i j,
    B.heightScalar.vomega (F.domain w) (F.T w) (nc (x i)) (nc (x j)) =
      (lie q).harmonic.quat.omega (u i) (u j)
  beat w {f} : l.Badge f → 0 < f.mass → ∀ i,
    (lie q).reliance (F.slot w f) (x i) (u i) = (lie q).pulse f (u i)
  right {f} : l.Badge f → ∀ z, l.Badge (f.right z)

structure Tempo (l : t.Label q.G) (S : Set (lie q).harmonic) : Prop where
  dense : Dense S
  cantus {ι : Type} [Fintype ι] (v : ι → (lie q).harmonic) :
    ∃ (e : Type) (_ : Fintype e) (y : ι → e → GaussRat), ∃ G V, Cantus v y G V
  rhythm {ι : Type} [Fintype ι] {u : ι → (lie q).harmonic} (h : ∀ i, u i ∈ S) :
    ∃ (d : Type) (_ : Fintype d) (x : ι → d → GaussRat), ∃ F, Rhythm l u x F

class Metronome (T : Tower B) [T.Valid] : Prop where
  plays {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
      (s : l.RunSetup (T.motion q)) : ∃ S, Tempo l S

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
