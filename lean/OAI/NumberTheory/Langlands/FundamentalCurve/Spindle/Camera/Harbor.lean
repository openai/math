module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Beam
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Etude
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Pivot

/-!
# Mooring a camera
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]

namespace Camera
variable (a : Camera U Λ H)

/-- Cuts on graded output, the raw input for relaxation. -/
abbrev quay (w : Tree) (c : Col) (i : I) := Sb (c.eval (w.eval (a.Y i)))

/-- Sequences. -/
abbrev cord (w : Tree) (c : Col) := ∀ i, a.quay w c i

abbrev stake (w c i) : a.quay w c i → Prop := (a.drum w c i).reg

def Sound {c} (x : a.cord w c) : Prop := ∀ i, a.stake w c i (x i)

/-- Vertical matrix etude played via a beam, on the graded output. -/
abbrev play (b : Beam M U w J) (c : Col) (i) : Chart (a.quay w c i) J :=
  (a.good w c i).etude (a.frame b i)

/-- Scalar price before passage to UL. -/
abbrev price (b : Beam M U w J) {c : Col} (A) (i) (K : a.quay w c i) :=
  M.eval ((a.drum w c i).cash K) (a.aim b A i)

lemma score (b : Beam M U w J) {c} (A) (i) (K : a.quay w c i) :
    (a.play b c i).deg K A = a.price b A i K := rfl

variable {D : Ac.{0}} [Abel D] [Measured D] [Tensor D]

structure Harbor (Z : D) where
  hub : Hub U C D
  pivot : Pivot hub a.Y Z

namespace Harbor
variable {a} {Z : D} (p : a.Harbor Z)

abbrev pivotAt (w c) := (p.pivot.word w).col c

abbrev lim (w c) : RankLimit U (a.quay w c) (fun _ => 1) (Studio.cut Z w c) :=
  (p.pivotAt w c).limit

variable {c : Col}

abbrev q (x : a.cord w c) := p.lim w c x

lemma rank (x : a.cord w c) : Tendsto (fun i => rk (x i)) U.f (𝓝 (rk (p.q x))) :=
  (p.pivotAt w c).rk_cut x

lemma eq_iff (x y : a.cord w c) :
    p.q x = p.q y ↔ Tendsto (fun i => rdist (x i) (y i)) U.f (𝓝 0) := by
  simp only [q,(p.lim w c).eq_iff,one_mul]

lemma q_inf (x y : a.cord w c) : p.q (x ⊓ y) = p.q x ⊓ p.q y := map_inf ..
lemma q_sup (x y : a.cord w c) : p.q (x ⊔ y) = p.q x ⊔ p.q y := map_sup ..
lemma q_bot : p.q (w := w) (c := c) ⊥ = ⊥ := map_bot _
lemma q_top : p.q (w := w) (c := c) ⊤ = ⊤ := map_top _

lemma q_mono {x y : a.cord w c} (h : x ≤ y) : p.q x ≤ p.q y :=
  (p.lim w c).mono (Eventually.of_forall h)

end Harbor

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
