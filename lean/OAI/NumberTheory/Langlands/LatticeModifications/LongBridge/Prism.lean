module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Seed
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Scope
public import OAI.NumberTheory.Langlands.LatticeModifications.FilmAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Grid
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Tape

/-! Through long lattices to pressure: apparatus on a single object. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open Filter
open scoped Topology

variable [Serre.Available.{0}] {I : Type} {g : PIT.Fog I} {d : Dial g}
variable {A : Type}

structure Prism (A : Type) (d : Dial g) where
  X : g.world
  film : Film A (d.roll X)

namespace Prism

variable (p : Prism A d)

abbrev M := p.film.M
abbrev L := p.film.L

/-- Pulled-back main lattice. -/
abbrev m := d.get p.M

structure Built : Prop where
  flat : d.Flat p.X
  le : p.M ≤ BL.base _

/-- Aperture lattice (in formal windows). -/
def edge (c : Clock) (j : ℚ) (m : A) (n : ℕ) (x : ℝ) :=
  p.L m (c.ask j n x) (c.t n)

/-- Corresponding subobject of `X`. -/
abbrev leaf (c : Clock) (j : ℚ) (m : A) (n : ℕ) (x : ℝ) :=
  d.get (p.edge c j m n x)

variable [GeneralizedBooleanAlgebra A] {μ : A → ℝ} {Ω : A}

structure Fenced (μ : A → ℝ) (j : ℚ) : Prop extends p.Built where
  law : ∃ b : Pane.Law, b.ok j ∧ Pane.Fenced p.M p.L μ b

structure Ready (μ : A → ℝ) (j : ℚ) : Prop extends p.Built where
  view : ∃ b : Pane.Law, b.ok j ∧ p.film.View μ b

lemma Ready.fenced {p : Prism A d} {j : ℚ} (h : p.Ready μ j) : p.Fenced μ j := by
  obtain ⟨b,hb,hv⟩ := h.view
  exact ⟨h.toBuilt, b, hb, hv.toFenced⟩

def PickPlays (c : Clock) (s : Scope μ Ω) (j : ℚ) (k : s.R.Pick) : Prop :=
  ∃ r, Pane.Plays s.R.U.f (fun _ => p.M)
    (fun t => p.edge c j (s.mask k t) t.1)
    (fun t => μ (s.mask k t)) r

/-- Almost inclusion of leaf at surcharge `ε` in the final pane. -/
def PickGap (s : Scope μ Ω) (q : ℕ → Pane.Grid) (k : s.R.Pick) (ε : ℝ) : Prop :=
  Tendsto (fun t : s.R.T =>
    let m := s.mask k t
    let a := q t.1
    gap (p.L m (a.aperture ε) a.T) (a.P p.M (p.L m) a.n 0) / μ m)
    s.R.U.f (𝓝 0)

end Prism

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
