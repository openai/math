module

public import OAI.NumberTheory.RankCircuits.DeskTheory.API
public import OAI.NumberTheory.RankCircuits.Analytic.Hartley

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Spectrum DeskTheory Module Real
open scoped NumberField

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
         {S : Scene} {P : Setup F S}

/-- Tag in power `m` on `b`, in coefficient field `K` with a named color/embedding. -/
def PowerTag (ι : K →+* F) (b : Band) (m : ℕ)
    {α : Type} (d : Desk P α) (f : α → 𝓞 K) : Prop :=
  ∀ (v : FinPlace F) (G : Frame S) (j : Band), j.Inside b →
    (d.world v).Tag G (G.slab j) (v.2.comp ι) m f

/-- A packet (desk on an alphabet coded by integral letters) on a
finite nonempty lane set. -/
structure Batch (P : Setup F S) (K : Type) [Field K] where
  α : Type
  desk : Desk P α
  I : Type
  [lanes : Fintype I]
  [lanes_ne : Nonempty I]
  signal : α → I → 𝓞 K
  inj : Function.Injective signal

namespace Batch
attribute [instance] lanes lanes_ne

variable (x : Batch P K)

/-- Number of lanes. -/
def N : ℝ := Fintype.card x.I

omit [NumberField K] in
lemma N_pos : 0 < x.N := by unfold N; positivity

/-- Height per lane. -/
def h : ℝ := x.desk.ht / x.N
/-- Entropy per lane. -/
def e : ℝ := x.desk.e / x.N

/-- Tag on every lane. -/
def Tagged (ι : K →+* F) (b : Band) (m : ℕ) : Prop :=
  ∀ i, PowerTag ι b m x.desk fun a => x.signal a i

/-- In the real-coordinate cube of side exp(w), centered at zero. -/
def Cube (w : ℝ) : Prop :=
  ∀ a i (σ : Arch K), |har σ (x.signal a i)| ≤ exp w / 2

/-- Price excess: height minus volume term prepaid at the harvest rate. -/
def excess (b : Band) (m : ℕ) : ℝ :=
  x.h - ((m : ℝ) * b.mu / finrank ℚ K) * x.e

end Batch
end OAI.NumberTheory.RankCircuits.Sharp
