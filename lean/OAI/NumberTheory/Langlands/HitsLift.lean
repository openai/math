module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Setup
public import OAI.NumberTheory.Langlands.PassiveGraph
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Scaled

/-!
# Surjectivity in a horizontal ring

Column convention throughout calibration. A matrix `Hits` a projector
if it is split onto its image, having exactly that projector's image.
Some functoriality, then the sheet lemmas: invertibility over the
coefficient field implies invertibility in the slot ring, on integral
matrices; `Fills` a row-set implies `Hits`.
-/

public section

namespace OAI.NumberTheory.Langlands

namespace Hits

open PageMatrix

variable {A D I R : Type*} [Fintype A] [Fintype D] [Fintype I] [Ring R]
  {L : Matrix D A R} {b : Matrix D D R}

/-- Extend output by zero. -/
theorem out [DecidableEq I] (h : Hits L b) (d : D ↪ I) :
    Hits (inc (R := R) d * L) (box d b) := by
  obtain ⟨t, ht⟩ := h.right
  refine ⟨?_, t * prj (R := R) d, ?_⟩
  · rw [box_inc_assoc, h.left]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc L, ht, ← Matrix.mul_assoc]
    rfl

/-- Use the incoming stage without changing image. -/
theorem through {x : Matrix A I R} {a : Matrix A A R}
    (h : Hits L b) (hx : Hits x a) (ha : L * a = L) :
    Hits (L * x) b := by
  obtain ⟨t, ht⟩ := h.right
  obtain ⟨y, hy⟩ := hx.right
  refine ⟨by rw [← Matrix.mul_assoc, h.left], y * t, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc x, hy, ← Matrix.mul_assoc, ha, ht]

/-- Ring representation change on square matrices, e.g. Kronecker
inflation. -/
theorem rep [DecidableEq D] [DecidableEq I]
    {S : Type*} [Ring S] {x : Matrix D D R}
    (h : Hits x b) (f : Matrix D D R →+* Matrix I I S) :
    Hits (f x) (f b) := by
  obtain ⟨t, ht⟩ := h.right
  exact ⟨by rw [← map_mul, h.left], f t, by rw [← map_mul, ht]⟩

end Hits

namespace WeightMonodromy.Period

variable {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq ι]

namespace Sheet

variable {E G : Type} [Field E] [NumberField E] [Group G] [TopologicalSpace G]
  {d : ℕ} (S : Sheet E G d)

variable (f : S.O →+* R) (h : IsUnit (S.ell : R))

include h

lemma isUnit_of_nonzero (x : S.O) (hx : x ≠ 0) : IsUnit (f x) := by
  obtain ⟨n, hn⟩ := exists_scale (fun _ : Unit => (x : S.K)⁻¹)
  let y : S.O := ⟨(S.ell : S.K)^n * (x : S.K)⁻¹, hn ()⟩
  have hy : x * y = S.ell ^ n := by
    rw [mul_comm]
    have : (x : S.K) ≠ 0 := fun he => hx (Subtype.ext he)
    exact Subtype.ext (by simp [y, this])
  suffices IsUnit (f x * f y) from
    ((((Commute.all x y).map f).isUnit_mul_iff).mp this).1
  rw [← map_mul, hy, map_pow, map_natCast]
  exact h.pow _

lemma lift_invertible (M : Matrix ι ι S.O) (hM : IsUnit (M.map S.ι)) :
    IsUnit (M.map f) := by
  obtain ⟨n, T, hl, hr⟩ := scaled_inverse M hM
  change M * T = S.ell ^ n • 1 at hl
  have c := (show Commute M T from hl.trans hr.symm).map f.mapMatrix
  refine (c.isUnit_mul_iff.mp ?_).1
  rw [← map_mul, hl, map_nsmul, map_one, nsmul_eq_mul, mul_one, Nat.cast_pow]
  have m := h.map (Matrix.scalar ι)
  rw [map_natCast] at m
  exact m.pow _

lemma lifted_V : IsUnit (S.V.map f) :=
  S.lift_invertible f h S.V S.isUnit_V

lemma lifted_J : IsUnit (S.J.map f) :=
  S.lift_invertible f h S.J S.isUnit_J

lemma lifted_fills {M : BoxMat d S.O} {s} (hM : S.Fills M s) :
    Hits (M.map f) (proj s) := by
  obtain ⟨n, T, hT⟩ := hM.scaled
  have m := h.map (Matrix.scalar (Fin d))
  rw [map_natCast] at m
  change Hits (f.mapMatrix M) _
  refine ⟨?_, f.mapMatrix T * ((m.pow n).unit⁻¹).val, ?_⟩
  · rw [← mapMatrix_proj f, ← map_mul, hM.1]
  · rw [← Matrix.mul_assoc, ← map_mul, hT, map_nsmul, mapMatrix_proj, nsmul_eq_mul',
      Nat.cast_pow, Matrix.mul_assoc, (m.pow n).mul_val_inv, mul_one]

end Sheet
end WeightMonodromy.Period

end OAI.NumberTheory.Langlands
