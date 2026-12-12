module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.RHODE

/-!
# Families on a punctured line

A journey encodes the Betti and de Rham sides in bases. Betti
coordinates are in an integral basis at the anchor. Along any path
from there we have a period matrix, sending the transported Betti
basis to columns in one global de Rham frame.

Here and in the sequel:
* local systems in monodromy form (loop representations, with fibers
  in coordinates transported along paths, so precomposing the path
  by a loop changes basis by the loop matrix);
* algebraic bundles with connection on the affine represented by
  matrices for the connection (global basis, column vectors);
* equations for horizontal sections and maps by ordinary derivative
  in the affine coordinate point-by-point over ℂ.

By derivative along routes (`RH.HasD`) we mean: at the endpoint of
every path, the germ obtained by direct continuation has the given
derivative.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Matrix Curves RH Polynomial

variable {B : L.Base} {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

structure Journey (B : L.Base) (n : Type) [DecidableEq n] [Fintype n] where
  mon : B.Loop → Matrix n n ℤ
  P : Route B → GL n ℂ

/-- A map: integral constant Betti matrix and de Rham matrix of regular
functions over ℚ. -/
structure Strand (B : L.Base) (m n : Type) where
  b : Matrix n m ℤ
  d : Matrix n m B.line.R

/-- Compatibility with periods (hence horizontality). -/
def Strand.Connects (f : Strand B m n) (J : Journey B m) (K : Journey B n) : Prop :=
  ∀ r, (K.P r).val * f.b.map (algebraMap ℤ ℂ) = f.d.map r.evR * (J.P r).val

/-! ## Equations -/

abbrev Potential (B : L.Base) (n : Type) :=
  Route B → Matrix n n ℂ

/-- Connection with at most logarithmic singularities at the
finite punctures, evaluated in the given frame:
`N dz / d`, denominator `d = B.line.d`. -/
abbrev finiteConn (B : L.Base) (N : Matrix n n ℚ[X]) : Potential B n :=
  fun r => r.conn N

/-- Connection specified for the reciprocal coordinate `t = 1/z`
as `N(t) dt / (t q(t))`. -/
def reciprocal (B : L.Base) (q : ℚ[X]) (N : Matrix n n ℚ[X]) : Potential B n :=
  fun r => (-(r.z⁻¹ ^ 2)) • conn (X * q) N r.z⁻¹

/-- Horizontal map: `dT = T N₁ − N₂ T`. -/
def Horizontal (N₁ : Potential B m) (N₂ : Potential B n)
    (T : Matrix n m B.line.R) : Prop :=
  HasD (fun r => T.map r.evR) (fun r => T.map r.evR * N₁ r - N₂ r * T.map r.evR)

structure InvDenom (B : L.Base) (q : ℚ[X]) : Prop where
  zero : q.eval 0 = 1
  nonzero (z : B.plane) : evQ (z : ℂ)⁻¹ q ≠ 0

/-- Regular singular at infinity: an invertible algebraic change
of frame brings us to a connection in reciprocal form, log pole
at `t = 0`. All over ℚ. -/
def Regular (N : Potential B n) : Prop :=
  ∃ q, InvDenom B q ∧ ∃ M, ∃ T : GL n B.line.R,
    Horizontal N (reciprocal B q M) T.val

/-- Residue at zero (since the denominator has shape `X * (1 + ...)`). -/
def cuspRes (N : Matrix n n ℚ[X]) : Matrix n n ℚ :=
  N.map (evalRingHom 0)

def pre (p : B.Loop) (r : Route B) : Route B :=
  ⟨_, p.trans r.path⟩

namespace Journey

variable (J : Journey B n)

/-- Transformation law. -/
def Travels : Prop :=
  ∀ p r, (J.P (pre p r)).val = (J.P r).val * (J.mon p).map (algebraMap ℤ ℂ)

structure LoopRep : Prop where
  unit (p) : IsUnit (J.mon p)
  refl : J.mon (.refl _) = 1
  trans (p q) : J.mon (p.trans q) = J.mon q * J.mon p

/-- Columns of periods are horizontal for the connection. -/
def Runs (N : Potential B n) : Prop :=
  HasD (fun r => (J.P r).val) (fun r => -(N r * (J.P r).val))

/-- Explicit local charts on small disks. The period basis at
the center continues throughout as a holomorphic horizontal basis,
along any path in the disk. -/
def Charts (N : Matrix n n ℚ[X]) : Prop :=
  ∀ r : Route B, ∃ d : ℝ, 0 < d ∧ Metric.ball r.z d ⊆ B.plane ∧
    ∃ Y : ℂ → GL n ℂ,
      (∀ y ∈ Metric.ball r.z d, HasDerivAt (fun w => (Y w).val)
        (-(conn B.line.d N y * (Y y).val)) y) ∧
      ∀ {x : B.plane} (p : Path r.x x), (∀ t, (p t : ℂ) ∈ Metric.ball r.z d) →
        J.P ⟨x, r.path.trans (.mk p)⟩ = Y x

/-- Local unipotence up to `e`-th power in the indicated region.
We test all loops there. -/
def LocalPower (D : Set ℂ) (e : ℕ) : Prop :=
  ∀ (r : Route B) (p : Path r.x r.x), (∀ t, (p t : ℂ) ∈ D) →
    IsNilpotent (J.mon ((r.path.trans (.mk p)).trans r.path.symm) ^ e - 1)

structure Quasi : Prop where
  finite (z) (hz : z ∈ B.poles) : ∃ d : ℝ, 0 < d ∧ ∃ e, 0 < e ∧ J.LocalPower (Metric.ball z d) e
  infinity : ∃ d : ℝ, 0 < d ∧ ∃ e, 0 < e ∧ J.LocalPower { z | ‖z⁻¹‖ < d } e

def CuspUnipotent : Prop :=
  ∃ d : ℝ, 0 < d ∧ J.LocalPower (Metric.ball 0 d) 1

/-- Regular singular data in a frame of the canonical extension at
zero, with quasi-unipotent local monodromies and unipotent at zero.
(Logarithmic with nilpotent residue is our convention of canonical
extension here.) -/
structure Good (N : Matrix n n ℚ[X]) : Prop where
  loopRep : J.LoopRep
  travels : J.Travels
  runs : J.Runs (finiteConn B N)
  charts : J.Charts N
  regular : Regular (finiteConn B N)
  nil : IsNilpotent (cuspRes N)
  quasi : J.Quasi
  cusp : J.CuspUnipotent

end Journey

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
