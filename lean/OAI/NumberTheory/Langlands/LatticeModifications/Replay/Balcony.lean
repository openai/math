module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Spin
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.RecordWard
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.BoardGoal

/-! # PP-performance obstruction seam -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open _root_.CategoryTheory UpperHalfPlane Filter
open ArithmeticGeometry.Langlands.Slot Sweep

open Recording
open scoped Ac
variable {R : Route} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]

/-- A realization of the raw pairing in a tensor category. -/
structure Balcony (P : Partner (R.X 0) R.f) (D : Ac.{0}) [Tensor D] [Abel D] [Measured D] where
  left : AF P.Left D
  right : AF R.D D
  flat : AF R.D D
  openUp X Y : IsoA (flat (P.op X Y)) (left X ⊗ₒ right Y)
  natural {X X' : P.Left} {Y Y' : R.D} (f : Mor X X') (g : Mor Y Y') :
    flat.map (P.op.map f g) ≫ₐ (openUp X' Y').hom =
      (openUp X Y).hom ≫ₐ left.map f ⊗ₐ right.map g
  exact : flat.Exact
  left_len (X) : len D (left X) = P.rank X
  right_len (Y) : len D (right Y) = (R.Q 0).sine R.f Y
  amount (X) : len D (flat X) = (R.Q 0).sine R.f X

variable {E : R.LastEdge} {I : Type}
namespace Balcony

variable (d : Balcony P D) (b : Spin h) (u : I → h.Index) (F : Film E P h) (A : Coals₀ (R.X 1))

@[instance_reducible]
def realize (σ : h.Index) : AF R.D D := (b.on σ).seq d.flat

@[instance_reducible]
def box : Room I D := ⟨fun i => d.left (F.A (u i) A), fun _ => d.right F.B⟩

def seat (pos : (R.Q 0).Ioc R.f (R.f+1) (E.L.obj A.val)) (i j : I) :
    IsoA (d.realize b (u i) (R.H (E.L.obj A.val))) ((d.box u F A).pair i j) :=
  (d.flat.iso (F.cast b (u i) A pos).symm).trans (d.openUp ..)

end Balcony

/-- A prism can be PP-tested on any balcony. -/
def Sellout (s : Show R) (h : Colors (R.X 0)) (P : Partner (R.X 0) R.f) (gain ε : ℝ) : Prop :=
  ∃ Z : ℝ, 0 < Z ∧ ∀ (n : ℕ) (η ρ : ℝ), 0 < η → 0 < ρ →
    ∃ N, ∃ᶠ t in atTop, ∃ (E : R.LastEdge) (F : Film E P h)
      (A : Coals₀ (R.X 1)),
      let T := E.L.obj A.val
      ∃ g : Prism R T, g.Glint s t gain ε ∧ (R.Q 0).mass T ≤ Z ∧
        (ρ ≤ (R.Q 0).sine R.f (R.H T) →
        ∀ (pos : (R.Q 0).Ioc R.f (R.f+1) T) (b : Spin h)
          {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [TensorMeasured D] [Flex D] (d : Balcony P D)
          {I : Type} (u : I → h.Index),
          Requests (fun i j => g.frame.on (d.realize b (u i)) (d.seat b u F A pos i j))
            g.code n η N (bits (s.n t)))


/-- Width obstruction shim. -/
def Curtain : Prop :=
  ∀ {R : Route} {s : Show R} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}
    {c gain : ℝ}, 0 < c → 0 < gain → Signals s → Spin h →
    (∀ᶠ t in atTop, Vertices P h (s.read t 0) (s.n t) c) →
    P.Armed → P.duo.Pairable →
    (∀ ε, Small ε → Sellout s h P gain ε) → False

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
