module

public import OAI.NumberTheory.Transcendence.Schanuel.Winding.Basic
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Recovery

/-!
# Absorbing wrap-around

Receipt on keeping the **whole triangle** of a window, to back
the preview of two-circles recovery. Even on the **whole output**,
on good windows the cyclic error fits in the common lower bound.
Checking at a single radius — then the retained triangular terms
identify between radii as in Vee.

Close reuse of OAI.NumberTheory.Transcendence.PeriodRelations Winding.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Winding Presentation Circuit Disk ShiftedLattice Window Filter SurfaceEnergy.JetCost
open scoped Kronecker

/-- Triangular terms (spelling out `Winding.triangle` here for
statement independence; from `Winding.Analytic`).
Uses the iterated slope formula for Taylor coefficients. -/
def deltaBlock {X Y : Type} (J : ℂ → Matrix X Y ℂ) (n : ℕ) (z : ℂ) :
    Matrix (Fin n × X) (Fin n × Y) ℂ :=
  Matrix.of fun i j => if j.1.val ≤ i.1.val then
    (Function.swap dslope 0)^[i.1.val - j.1.val] (fun w => J w i.2 j.2) 0 *
      z ^ (i.1.val - j.1.val) else 0

variable {ι : Type}

section

variable {W : Env ι} [Sound] [HasCellAction] {X : ThermalReg W.thermalScale}
variable {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]
local notation "N" => (fun i => P * m i)

/-- On the whole output: the cyclic error restricted to these input modes
is absorbed in the common floor. The entire triangular term is included,
even before passing to the window innovation. And within the innovation
we keep this window's triangle. -/
structure Kept (S : Disk.Pad W X) (floor : Cell W (beltP P m ◇ X)) (z : ι → ℂ)
    (Y : Cell W (beltP P m ◇ X)) (p : Fin P) : Prop where
  floor_le : floor ≤ Y
  wrap : Sends (cellO W (rackP m) ⊠ S.x) floor
    (fun i => (Winding.spin (N i) (fun j => S.mat i (z i * sample j)) -
      deltaBlock (S.mat i) (N i) (z i)) *
      ((rd (port p (m i))).conjTranspose ⊗ₖ 1))
  whole : Sends (cellO W (rackP m) ⊠ S.x) Y
    (fun i => deltaBlock (S.mat i) (N i) (z i) * ((rd (port p (m i))).conjTranspose ⊗ₖ 1))
  window : Sends (cellO W (rackP m) ⊠ S.x) (scan (m := m) (X := X) p Y)
    (fun i => deltaBlock (S.mat i) (m i) (z i))

end

/-- K4saving for one radius, in the ultrafilter. -/
def Covered (F : Pod ι) (w : Board ι) (u D : ℝ) (p : Fin w.P) : Prop :=
  ∀ᶠ i in F.b.U, 4*D ≤ F.b.t i * (w.N i - (((p.val:ℝ)+1) * w.m i - 1)) * u

/-- Wrap absorption on disk approximants with double-width strip.
`D` is the LR parameter in our units. -/
def Absorb : Prop :=
  ∀ [InterpolationSystem] {ι : Type} (F : Pod ι) (w : Board ι),
    Batch.Cheap F.W.toPace w.all →
    ∀ (X : Safe F.C.mood) (v : Vane F.s F.p X) (d : Hall F.C X)
      (D : ℝ) (_ : ∀ z, Through z → Strip (v.out z) d (2*D)),
    ∀ u : ℝ, 0 < u → ∀ z : ι → ℂ, (∀ i, ‖z i‖ = Real.exp (-u)) →
    -- Sample array (block output push from repeated source)
    ∃ y : Hall F.C (w.Belt F ◇ X),
      Pushes (cellO F.W (rackP w.N) ⊠ v.pad.x) y.toCell
        (fun i => OAI.Analysis.MatrixNorm.rowBlockDiagonal fun j => v.pad.mat i (z i * sample j)) ∧
      -- In Fourier coordinates:
      let Y := run (X := Cell F.W) (dftGate w.N ⨷ (idG : X.post ⇝ _)) y.toCell
      Pushes (cellO F.W (rackP w.N) ⊠ v.pad.x) Y
        (fun i => Winding.spin (w.N i) (fun j => v.pad.mat i (z i * sample j))) ∧
      ∀ p, Covered F w u D p →
        Kept (m := w.m) v.pad (shift (cellO F.W (rackP w.N) ⊠ d.toCell) (-(2*D))) z Y p

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
