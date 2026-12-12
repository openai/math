module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.AmplifiedTests

/-!
# Branch permutations for amplified tests (formal version)

Variant for *Arithmetic estimates* §13.3. In addition to the analytic version
(`Charges`), this one at all degrees, independent of convergence.
Original amplitudes held fixed (more precisely: changing embedding
but retaining the values of all unamplified endpoint coefficients).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open VolumeComparison Puiseux

variable {K L : Type} [Field K] [Field L]
variable [ExpressionTests]

/-- Replacing the root-of-w variable by `u` times that
variable in the first expansion, one gets a relabeling
of the second expansion via `e`. -/
def Reorders {X : Type} (σ τ : K →+* L) (u : L)
    (e : Equiv.Perm X) (M : Matrix X X (Puiseux Bool K)) : Prop :=
  ∀ g, u ^ (g false : ℤ) • (coeffM M g).map σ =
    ((coeffM M g).map τ).submatrix e e

namespace HodgeEstimate

variable (c : HodgeEstimate K)

def Extends (i : ℕ) (σ τ : K →+* L) :=
  c.r.Gates fun f => ∀ g,
    (coeffM (f i).val g).map σ = (coeffM (f i).val g).map τ

abbrev permutation (i : ℕ) (p : Equiv.Perm (Fin c.a.d)) :
    Equiv.Perm (c.full i) :=
  Rig.fork _ _ _ p

structure Relabel (i : ℕ) (σ τ : K →+* L) (u : L)
    (p : Equiv.Perm (Fin c.a.d)) : Prop where
  root (j : Fin c.a.d) : u * σ c.a.ζ ^ j.val = τ c.a.ζ ^ (p j).val
  gates v : (c.wye v).Gates fun f =>
    Reorders σ τ u (c.permutation i p) (f i).val
  tests v a q j :
    Reorders σ τ u (c.permutation i p) ((c.test v i a).block q j)

structure Transpose : Prop where
  relabel {F : Type} [Field F] (i : ℕ) (σ τ : K →+* F) (u : F) :
    c.Extends i σ τ → u ^ c.a.d.val = 1 → ∃ p, c.Relabel i σ τ u p
  masks i p v : (c.wye v).Filters fun s =>
    ∀ x, c.permutation i p x ∈ s i ↔ x ∈ s i
  acts i p :
    let M := c.cable.modem tick i
    M.net.Local M.net (c.permutation i p)

end HodgeEstimate

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
