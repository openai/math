module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Debit
public import OAI.NumberTheory.Langlands.LatticeModifications.BrocadeInvoice

/-! # Normalized rates

Numerical geometry for a pair chamber: actual speed, actual colors,
and reference offset. Contact aperture fixed at one. Unary and mixed rates use
the inverse reference volume and its square, respectively.
Positive widths measured in the **actual** widths (before any normalization).
Exceptional rate here includes the scalar argument for plaque mass, but not
mask area. -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost

open Wall Supply
variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}


/-- Actual width space (panel widths). -/
abbrev Width (S : FieldSetup K) := S.clock.Panel → ℝ

structure Rates (g : Rise l Unit) where
  offset : S.Leg → ℝ
  speed : Width S
  colors : Col → S.clock.Color
  weave : Brocade (g.shape g.base)

namespace Rates

variable (r : Rates g)

abbrev κ := S.clock.kappa r.offset r.speed
abbrev σ := (S.clock.vol r.offset)⁻¹

/-- The actual width. -/
def span (F : Face) : (F → ℝ) →ₗ[ℝ] Width S :=
  S.clock.span.comp (S.clock.polar fun i => r.colors i)

def reach (F : Face) (x : Col → ℚ) : Width S :=
  r.span F fun i => x i

def unary (w : Width S) : ℝ := r.σ * S.clock.volume w
def peak (w : Width S) : ℝ :=
  r.σ ^ 2 * S.clock.contact r.speed (S.clock.signed w) 1

def arrange (g : Rise l Unit) (w : Width S) : (g.shape g.base).Panel → ℝ :=
  fun i => w ((g.panel g.base i).2)

def drip (s : ℝ) (w : Width S) (z : ℝ) : ℝ :=
  r.σ * (s * r.weave.form.vol (arrange g w, z))

def debit (s : ℝ) (w : Width S) (z : ℝ) : ℝ :=
  let T := g.shape g.base
  r.σ ^ 2 * (s * Ribbon.charge T.panelDim (arrange g r.speed)
    (fun i => (Ribbon.xi T i, 0)) r.weave.form (arrange g w, z) 1)

structure OK (m : ℕ) : Prop where
  pos (i) : 0 < r.speed i
  dim : (g.shape g.base).dim = m + m
  tips : r.weave.form.Tips m

end Rates

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost
