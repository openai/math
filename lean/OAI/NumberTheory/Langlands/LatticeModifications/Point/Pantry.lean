module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Riff
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bean.Spindle

/-!
# Fixed palette and riff

Kitchen inputs. Dimension S.dim positive. X is where we set up
the loom. H is nominal polarization at unit width.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Wall Ordnance

variable {R : Roster} {S : Shape R} {A : Ordnance S}

structure Pantry (A : Ordnance S) where
  I : Type
  [ord : LinearOrder I]
  [top : OrderTop I]
  [ft : Fintype I]
  V : Type
  [fv : Fintype V]
  X : A.Rig
  H : X.Chord
  album : Album A
  r : Riff X
  w : Bean X.Fingers V I
  L : V → X.Chord
  P : ℝ
  σ : ℝ

attribute [instance] Pantry.ord Pantry.top Pantry.ft Pantry.fv

namespace Pantry
variable (p : Pantry A)

def blend (m : p.V → ℝ) := ∑ v, m v • p.L v

structure Good : Prop where
  club : A.Klavier
  works : p.r.Works p.album p.w p.L p.H
  σ_nonneg : 0 ≤ p.σ
  law : p.w.Law
  size : 1 ≤ p.w.K
  dim : p.w.F.r = S.dim
  pos : 0 < S.dim
  near : p.w.K^2 < p.P

structure Close (m : p.V → ℝ) (δ : ℝ) : Prop where
  mix : Bean.Mix (fun _ : Unit => m)
  paid : p.H - p.blend m ∈ p.X.farm.special.gd.weak
  covers : p.blend m - (1-δ) • p.H ∈ p.X.farm.special.gd.weak

structure Wells (U : p.r.Labels) (τ ε : ℝ) : Prop where
  good : p.r.WellRead U
  small : p.σ * p.r.waste p.album U ≤ τ^S.dim * ε

end Pantry

/-- Chunk count. -/
def portions (n : ℕ) := n+3

end OAI.NumberTheory.Langlands.LatticeModifications.Point
