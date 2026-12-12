module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma

/-!
# Presentation/register index types

`Frame ι` is the type of coordinate frames varying with the large parameter.
`Reg ι` is the non-degenerate case. `Mats Y X` is short for
`(i : ι) → Matrix (Y i) (X i) ℂ`. Matrix rows always index the output,
columns the input.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

/-- Coordinate frame depending on a parameter. -/
structure Frame (ι : Type) where
  idx : ι → Type
  [fintype : ∀ i, Fintype (idx i)]
  [decidableEq : ∀ i, DecidableEq (idx i)]

attribute [instance] Frame.fintype Frame.decidableEq

variable {ι : Type}

instance : CoeFun (Frame ι) (fun _ => ι → Type) := ⟨Frame.idx⟩

/-- Register: a nondegenerate coordinate frame. -/
structure Reg (ι : Type) extends Frame ι where
  [nonempty : ∀ i, Nonempty (idx i)]

attribute [instance] Reg.nonempty

instance : Coe (Reg ι) (Frame ι) := ⟨Reg.toFrame⟩
instance : CoeFun (Reg ι) (fun _ => ι → Type) := ⟨fun X => X.idx⟩

abbrev Mats (Y X : Frame ι) := ∀ i, Matrix (Y i) (X i) ℂ

namespace Frame

/-- Product of frames. Reducible so instance synthesis on the coordinate
product agrees directly. -/
abbrev prod (X Y : Frame ι) : Frame ι := .mk fun i => X i × Y i

abbrev sum (X Y : Frame ι) : Frame ι := .mk fun i => X i ⊕ Y i

abbrev sigma (J : Frame ι)
    (X : ∀ i, J i → Type) [∀ i j, Fintype (X i j)]
    [∀ i j, DecidableEq (X i j)] : Frame ι :=
  .mk fun i => Sigma (X i)

abbrev const (ι X : Type) [Fintype X] [DecidableEq X] : Frame ι := .mk fun _ => X

def dim (X : Frame ι) (i : ι) : ℝ := Fintype.card (X i)

@[simp] lemma dim_prod (X Y : Frame ι) (i : ι) :
    (X.prod Y).dim i = X.dim i * Y.dim i := by simp [dim, prod]

@[simp] lemma dim_sum (X Y : Frame ι) (i : ι) :
    (X.sum Y).dim i = X.dim i + Y.dim i := by simp [dim, sum]

end Frame

namespace Reg

abbrev mkOf (X : ι → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)] : Reg ι :=
  .mk (.mk X)

/-- Product of registers. -/
abbrev prod (X Y : Reg ι) : Reg ι := .mk (X.toFrame.prod Y)
abbrev sum (X Y : Reg ι) : Reg ι := .mk (X.toFrame.sum Y)

abbrev const (ι X : Type) [Fintype X] [DecidableEq X] [Nonempty X] :
    Reg ι := mkOf fun _ => X

lemma dim_pos (X : Reg ι) (i : ι) : 0 < X.dim i :=
  Nat.cast_pos.mpr Fintype.card_pos
