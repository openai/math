module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Charts
public import OAI.NumberTheory.Transcendence.Curves.Cover.FrameDefs

/-!
# Label blocks

Statements for splitting the raw station frame according to **top** labels
(paper 1, needed for E/D and F). Use a rational frame of the normalization
adapted to multiplication by the level separator, then change basis by a
constant algebraic matrix. This gives raw formulas on the individual blocks
which are literally Galois equivariant.

Also: the more basic formal idempotent matrices in a whole normalization
frame (`Mark.D` and `MatricesTheorem`), used even for B.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Curves Matrix
open scoped LaurentSeries PowerSeries

section

variable {T F Sh : Type}
  [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  [Fintype Sh] [DecidableEq Sh]

variable {C : Core T F} {n : ℕ} [NeZero n] {A : Cover C.line}

namespace Mark

variable (m : Mark C n A) (b : A.Frame Sh)

def D (r : ZMod n) : Matrix Sh Sh ℚ⟦X⟧ :=
  (Cover.Cusp.mulMat b.toBasis (m.J r)).map LaurentSeries.regularPart

abbrev stat (q : ℕ) := C.station (m.D b) q

/-- Power series matrices don't require denominators depending on order,
and the `regularPart` truncation doesn't discard anything. -/
structure Regular : Prop where
  coe_D (r : ZMod n) :
    (m.D b r).map (HahnSeries.ofPowerSeries ℤ ℚ) =
      Cover.Cusp.mulMat b.toBasis (m.J r)
  denom (r i j) : PSDenom (m.D b r i j)

end Mark
end

class MatricesTheorem : Prop where
  regular
    {T F Sh : Type}
    [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
    [Fintype Sh] [DecidableEq Sh]
    {C : Core T F} {n : ℕ} [NeZero n] {A : Cover C.line}
    (m : Mark C n A) (b : A.Frame Sh) :
    m.Regular b

/-- Bottom labels. -/
abbrev Bott (F : Type) (n : ℕ) := F → ZMod n

abbrev Both (T F : Type) (n : ℕ) := Bott F n × (T → ZMod n)

section

variable {T F : Type}
  [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]

/-- Supply of station data with Galois and archimedean properties. -/
structure Block (C : Core T F) (ρ : GQ →* GL T ZHat) (n : ℕ) [NeZero n] where
  D : (T → ZMod n) → ZMod n → Matrix (Bott F n) (Bott F n) qbar⟦X⟧
  denom : ∃ d : ℕ, d ≠ 0 ∧ ∀ u r i j k,
    IsIntegral ℤ ((d:qbar) * PowerSeries.coeff k (D u r i j))
  galois (σ : GQ) (u r) :
    (D u r).map (PowerSeries.map σ.toRingHom) = D (labAct ρ σ u) r
  charts : (T → ZMod n) → Charts C n (Bott F n)
  valid (u) : (charts u).Valid
  arch (u r) :
    (D u r).map (PowerSeries.map (algebraMap qbar ℂ)) = (charts u).D r
  label (u s) : (charts u).label s = Sum.elim s u

variable {C : Core T F} {ρ : GQ →* GL T ZHat} {n : ℕ} [NeZero n]

abbrev Block.stat (B : Block C ρ n) (u : T → ZMod n) (q : ℕ) :=
  C.station (B.D u) q

/-- Additionally realizes the data as the spectral blocks of the actual cover
via a specified splitting, for F. -/
structure Split (l : Level C ρ n) extends Block C ρ n where
  b : l.A.Frame (Both T F n)
  S : Matrix (Both T F n) (Both T F n) ℚ
  Q : GL (Both T F n) qbar
  separator :
    S.map (algebraMap ℚ C.line.R) = Algebra.leftMulMatrix b.toBasis l.separator
  eigen :
    S.map (algebraMap ℚ qbar) * Q.val =
      Q.val * diagonal (fun i => l.η i.2)
  split (r) :
    (l.mark.D b r).map (PowerSeries.map (algebraMap ℚ qbar)) * Q.val.map PowerSeries.C =
      Q.val.map PowerSeries.C * blockDiagonal (fun u => D u r)

end

class BlockTheorem : Prop where
  supply
    {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
    {C : Core T F} {ρ : GQ →* GL T ZHat} {n : ℕ} [NeZero n]
    (l : Level C ρ n) : Nonempty (Split l)

end OAI.NumberTheory.Transcendence.MumfordTate.L
