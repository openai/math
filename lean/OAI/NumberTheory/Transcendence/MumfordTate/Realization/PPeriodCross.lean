module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodCross
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PPeriodPull
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtCross
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys

/-! # Cross compatibility for p-adic periods. Naturality. -/

public section

open AlgebraicGeometry Matrix CategoryTheory MonoidalCategory
open scoped TensorProduct Kronecker

namespace OAI.NumberTheory.Transcendence

open Groups Deep Arith.Local

namespace Cell.Frames

variable [ArtinKit] [Geo.DRComparison] (pp : PP) [pp.Spec]
  {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p}
  {k : Type} [Field k] {s : k →+* ℂ} {X Y : Cell (SchFT k)}
  {i j d : ℤ}
  {l m n : Type} [DecidableEq l] [Fintype l] [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

lemma pPeriodC_cross {u : k →+* Qpbar p} (hu : (pEmbedAlg p ι).comp u = s)
    (h : i+j=d) (a : X.Frames s i l) (b : Y.Frames s j m) (c : (X ⊗ Y).Frames s d n) :
    (crossDMat h a.d b.d c.d).map s *
        (glTens (a.pPeriodC pp p ι, b.pPeriodC pp p ι)).val =
      (c.pPeriodC pp p ι).val * crossMat s h a.b b.b c.b := by
  rw [pPeriodC, pPeriodC, ← map_glTens]
  refine pPeriodC_square pp hu ((X.isCart_bc _).prod (Y.isCart_bc _)) c
    (Expresses.toMatrix_lift ..) (Expresses.toMatrix_lift ..) ?_
  refine ((a.expresses_pPeriod pp (X.bc _) hu).pair (b.expresses_pPeriod pp (Y.bc _) hu)
      (tensorPair _ (crossET p h))).congr ?_ ?_
  · intro _
    erw [tensorPair_tmul, mul_one, Along.etLift_crossB]
    rfl
  · intro _
    erw [Along.pullD_crossD, pp.full_cross]

end Cell.Frames

namespace MumfordTate.FrameOp
open Cell.Frames

private lemma pad_square {l m : Type} [DecidableEq l] [Fintype l] [DecidableEq m] [Fintype m]
    {x y : GL l ℂ} {x' y' : GL m ℂ} {b d : Matrix m l ℂ}
    (hx : d * x.val = x'.val * b) (hy : d * y.val = y'.val * b) :
    b * (x⁻¹ * y).val = (x'⁻¹ * y').val * b := by
  have e : b = (x'⁻¹).val * (d * x.val) := by
    rw [hx, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  nth_rw 1 [e]
  rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc x.val, Units.mul_inv, Matrix.one_mul, hy, Matrix.mul_assoc]

lemma pad_natural [ArtinKit] [Geo.Comparison] (pp : PP) [pp.Spec] (p : Nat.Primes) (ι) :
    (pad pp p ι).Natural qbar where
  along ht f h a b :=
    pad_square (period_along f h a b) (pPeriodC_along pp (ht.pEmbedAlg_comp p ι) ..)
  shift hs h a b :=
    pad_square (period_shift h a b) (pPeriodC_shift pp (hs.pEmbedAlg_comp p ι) ..)
  cross hs h a b c := by
    have e := pad_square (period_cross h a b c)
      (pPeriodC_cross pp (hs.pEmbedAlg_comp p ι) h a b c)
    rw [← map_inv, ← map_mul] at e
    exact e

end MumfordTate.FrameOp
end OAI.NumberTheory.Transcendence
