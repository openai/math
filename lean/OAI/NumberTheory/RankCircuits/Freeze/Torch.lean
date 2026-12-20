/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Freeze.Bill
public import OAI.NumberTheory.RankCircuits.Archive.Lane
public import OAI.NumberTheory.RankCircuits.Grid.KArray3
public import OAI.NumberTheory.RankCircuits.Rectangle.Manifest

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square


variable (z : Archive)

/-- Non-spectator lane. -/
abbrev Rest := Active z.E ×ᵢ Pack z.E

/-- Vertical packed wave. -/
abbrev Vibe := z.Spect ⟶ᵢ Wave z.E

/-- Branch packed wave. -/
abbrev Swarm := z.k.Gal ⟶ᵢ Vibe z

/-- Packed integer angle steps. -/
abbrev Steps := z.Spect ⟶ᵢ ℤˢ

structure Torch where
  level : Level
  keys : Console z.E (Rest z)

variable {z}

@[internal] def uniform (v : Vibe z) : Swarm z := iconst _ v

theorem uniform_apply (v : Vibe z) (σ) : uniform v σ = v := iconst_apply ..

namespace Torch

variable (T : Torch z)

def y : Strings z.E := labels z.E T.level

@[trop_unfold] def c : ℕˢ := levelC z.E T.level ver

@[trop_unfold] def eta : ℝˢ := levelPrice z.E T.level ver

theorem y_good : Stringed T.y := labels_stringed _

theorem c_dvd : T.c ∣ masterN z.E := levelC_dvd ..

theorem eta_pos : 0 < T.eta := levelPrice_pos ..

@[internal] def vertical (v : Vibe z) : z.main.mat := T.keys.cast v

@[internal] def branch (u : Swarm z) : z.main.branch :=
  ★[a := T.keys](fun σ => Pas.bundle (fun i => Keys.mat a (u σ i)))

theorem branch_apply (u : Swarm z) (σ) : T.branch u σ = T.vertical (u σ) := by
  standardize; rfl

theorem branch_uniform (v : Vibe z) :
    T.branch (uniform v) = z.main.vert (T.vertical v) := by standardize; rfl

theorem branch_mul (u v : Swarm z) :
    T.branch (u*v) = T.branch u * T.branch v := by
  refine arr_ext fun σ => ?_
  rw [branch_apply,NF.stack_mul]
  have e : (T.branch u * T.branch v) σ = T.branch u σ * T.branch v σ := by
    standardize; rfl
  rw [e,branch_apply,branch_apply]
  exact T.keys.cast_mul ..

theorem branch_one : T.branch 1 = 1 := by
  refine arr_ext fun σ => ?_
  rw [branch_apply,NF.stack_one]
  have e : (1 : z.main.branch) σ = 1 := by standardize; rfl
  rw [e]; exact T.keys.cast_one

theorem branch_comm (u v : Swarm z) :
    T.branch u * T.branch v = T.branch v * T.branch u := by
  rw [← branch_mul,← branch_mul, show u*v = v*u by standardize; exact mul_comm ..]

@[internal] def pivot (k : Steps z) : Swarm z :=
  ★[j := job z.E, y := T.y](fun σ i => Keys.chip j (k i • Keys.gauge j y σ))

@[internal] def flagAt (c : ℕˢ) (k : Steps z) : Vibe z :=
  ★[j := job z.E, y := T.y](fun i => Keys.mark j c (k i • y))

@[internal] def flag (k : Steps z) := T.flagAt T.c k

@[internal] def rock (k : Steps z) : Swarm z :=
  T.pivot k * uniform (T.flag k)

theorem pivot_apply (k : Steps z) (σ i) :
    T.pivot k σ i = chip (k i • gauge T.y σ) := by standardize; rfl

theorem flagAt_apply (c) (k : Steps z) (i) :
    T.flagAt c k i = mark c (k i • T.y) := by standardize; rfl

theorem flag_apply (k : Steps z) (i) :
    T.flag k i = mark T.c (k i • T.y) := T.flagAt_apply ..

theorem rock_apply (k : Steps z) (σ i) :
    T.rock k σ i = tilt T.c T.y σ (k i) := by standardize; rfl

theorem pivot_zero : T.pivot 0 = 1 := by
  standardize; funext σ i; simp

theorem pivot_add (k m) : T.pivot (k+m) = T.pivot k * T.pivot m := by
  standardize; funext σ i
  simp [add_smul,Keys.chip_add]

theorem flag_zero : T.flag 0 = 1 := by
  standardize; funext i; simp

theorem rock_zero : T.rock 0 = 1 := by
  apply arr_ext; intro σ
  apply arr_ext; intro i
  rw [rock_apply,NF.stack_one,NF.rows_one]
  rw [show (0 : Steps z) i = 0 by standardize; rfl]
  exact tilt_zero ..

theorem branch_hawser (P : Pas.zMat z.Spect) (u v : Swarm z)
    (h : ∀ i j, P i j ≠ 0 → ∀ σ, u σ j = v σ i) :
    z.main.vert (z.k.hawser (Rest z) P) * T.branch u =
    T.branch v * z.main.vert (z.k.hawser (Rest z) P) := by
  refine arr_ext fun σ => ?_
  have g (A B : z.main.branch) : (A*B) σ = A σ * B σ := by standardize; rfl
  rw [g,g,branch_apply,branch_apply,Params.vert_apply]
  exact T.keys.cast_hawser (fun i j n => h i j n σ)

end Torch
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
