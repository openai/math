module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Tight
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ValuedDiagonalization

/-!
# Dual frames over a nonarchimedean valued field

The two matrices of a dual frame multiply to the identity after transposing
the second matrix. Reindexing and changes of basis with nonexpanding matrices
and inverses preserve the frame conditions.
-/

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound

open ThermalPrice Spectrum Tensor
open Matrix hiding vec
open scoped Classical
variable [HasFullValueGroup]

structure ValuedFrame (m : PortLayout) (X : Type) [Fintype X] (a : ℝ) where
  mat : Matrix X m.port ℂ
  op : EntrywiseNormBound mat 1
  tp (s : Side) {h : ℝ} (h_pos : 0 < h) :
    TP (m.scene (s.hub h) X) (vec mat)
      (far m h * bits X + a / Real.log 2)

structure ValuedDualFrame (m : PortLayout) (X : Type) [Fintype X] (a : ℝ) where
  nonneg : 0 ≤ a
  warp : ValuedFrame m X a
  weft : ValuedFrame m X a
  eq_one : warp.mat * weft.matᵀ = 1

variable {m : PortLayout} {X Y : Type} [Fintype X] [Fintype Y] {a : ℝ}

namespace ValuedFrame

variable (x : ValuedFrame m X a)

def turn (U : Matrix X X ℂ) (hu : EntrywiseNormBound U 1) : ValuedFrame m X a where
  mat := U * x.mat
  op := hu.mul₁ x.op
  tp s _ h_pos := (tp_mul (tp_site _ U) (x.tp s h_pos)).mono (zero_add _).le

@[implicit_reducible]
def reindex (e : Y ≃ X) : ValuedFrame m Y a where
  mat := x.mat.submatrix e id
  op := x.op.submatrix _ _
  tp s h h_pos := by
    rw [bits_eq, Fintype.card_congr e, ← bits_eq]
    exact (x.tp s h_pos).pull (M := m.scene (s.hub h) Y) (f := fun p => (e p.1, p.2))
      (fun _ _ _ r => ⟨fun he => congrArg e (r.1 he), r.2⟩)

end ValuedFrame
namespace ValuedDualFrame

variable (x : ValuedDualFrame m X a)

lemma eq [DecidableEq X] : x.warp.mat * x.weft.matᵀ = 1 := by convert x.eq_one

lemma fresh : ValuedOrthonormalRows x.warp.mat :=
  ⟨x.warp.op, _, x.weft.op.transpose, x.eq_one⟩

@[implicit_reducible]
def flip : ValuedDualFrame m X a where
  nonneg := x.nonneg
  warp := x.weft
  weft := x.warp
  eq_one := by simpa using congrArg transpose x.eq_one

@[implicit_reducible]
def gen : Gen X := ⟨m, x.warp.mat, x.fresh.surj⟩

lemma turn (U : Matrix X X ℂ) (hu : ValuedOrthonormalRows U) :
    ∃ y : ValuedDualFrame m X a, y.warp.mat = U * x.warp.mat := by
  obtain ⟨V, k, e⟩ := hu.retract
  refine ⟨⟨x.nonneg, x.warp.turn U hu.op, x.weft.turn Vᵀ k.transpose, ?_⟩, rfl⟩
  change U * _ * (Vᵀ * _)ᵀ = _
  rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc U,
    x.eq_one, Matrix.mul_one, e]

@[implicit_reducible]
def reindex (e : Y ≃ X) : ValuedDualFrame m Y a where
  nonneg := x.nonneg
  warp := x.warp.reindex e
  weft := x.weft.reindex e
  eq_one := by
    change (x.warp.mat * x.weft.matᵀ).submatrix e e = _
    ext
    simp [x.eq_one, Matrix.one_apply]

end ValuedDualFrame
end OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound
