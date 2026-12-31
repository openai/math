module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ArchMatch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic
import OAI.NumberTheory.Langlands.AFExact

/-! # Approximate gauges and reduced tensor degree -/

open OAI.NumberTheory.Langlands ArithmeticIntersections Arith
open scoped Ac

namespace OAI.NumberTheory.Langlands.FundamentalCurve

variable {R : Arith}

private theorem dlip {X C : R.C} [IsBundle C] {p : Mor C X} (hp : p.Epic)
    {T U : R.C} [IsTorsion T] {f : Mor T U} (hf : f.Epic) :
    |R.deg (X ⊗ₒ T) - R.deg (X ⊗ₒ U)| ≤ R.rk C * (R.deg T - R.deg U) := by
  have s := (IsBoundedSize.degree R).toIsTorsionSize
  let q := X ◁ₐ f
  have hq : q.Epic := (R.rightExact_left X).map_epic hf
  rw [R.deg_exact ⟨q.ker.incl_monic, q.exact_ker, hq⟩,
    add_sub_cancel_right, abs_of_nonneg (s.nonneg _),
    R.deg_exact ⟨f.ker.incl_monic, f.exact_ker, hf⟩, add_sub_cancel_right]
  have h : ExactA (X ◁ₐ f.ker.incl) q := (R.rightExact_left X f.exact_ker hf).1
  rw [← h.range, ← s.tensor_left]
  refine le_trans (s.le_of_epic (X ◁ₐ f.ker.incl).factor_epic) ?_
  exact s.le_of_epic ((R.rightExact_right _).map_epic hp)

private theorem reduce_est {X C : R.C} [IsBundle C] {p : Mor C X} (hp : p.Epic)
    {T M : R.C} [IsTorsion T] [IsBundle M] {f : Mor M T} (hf : f.Epic)
    (v : R.Place) (d : ℝ) (hd : 0 ≤ d) :
    |R.deg (X ⊗ₒ T) - R.rk M * R.deg (v.reduce 0 d X)| ≤
      R.rk C * (R.deg T + v.weight * d * R.rk M - 2 * R.deg (v.reduce 0 d T)) := by
  have h₁ := dlip hp (v.proj_epic 0 d T)
  have h₂ := dlip hp ((v.reduce_rightExact 0 d).map_epic hf)
  have s := (IsBoundedSize.degree R).toIsTorsionSize
  have shift (Y : R.C) [IsTorsion Y] : R.deg (Y ⊗ₒ v.line d) = R.deg Y := by
    rw [s.tensor_right, v.rk_line, one_mul]
  rw [v.shift_obj, ← R.deg_iso (tAssoc ..), shift, shift] at h₁
  rw [v.deg_reduce, width, sub_zero, max_eq_left hd] at h₂
  have e : R.deg (X ⊗ₒ v.reduce 0 d M) = R.rk M * R.deg (v.reduce 0 d X) := by
    have e : IsoA ((X ⊗ₒ M) ⊗ₒ v.window 0 d) ((M ⊗ₒ X) ⊗ₒ v.window 0 d) :=
      (tRight _).iso (tBraid ..)
    rw [v.reduce_obj, ← R.deg_iso (tAssoc ..),
      R.deg_iso e, R.deg_iso (tAssoc ..), v.reduce_obj,
      s.tensor_left]
  rw [e] at h₂
  calc
    _ ≤ _ := abs_sub_le _ (R.deg (X ⊗ₒ v.reduce 0 d T)) _
    _ ≤ _ := add_le_add h₁ ((abs_sub_comm ..).trans_le h₂)
    _ = _ := by ring


variable {S : Arith} {i : TMap R S} {v : S.Place} {g : Gauge R} {d ε : ℝ}
  (hr : ∀ A, S.rank (i.g A) = R.rank A)

include hr

public theorem image_torsion (g : Gauge R) : IsTorsion (i.c g.U.quot) :=
  S.rk_eq_zero.mp ((S.rank_iso (i.fiber.app _)).trans
    ((hr _).trans (IsTorsion.rk_eq _)))

public theorem image_rank (C : R.Bundle) : S.rk (i.c C.obj) = C.rank :=
  (S.rank_iso (i.bundle C).iso).trans (hr _)

public theorem Gauge.Approx.tensor (h : g.Approx i v d ε)
    {C : R.Bundle} {X : R.C} {p : Mor C.obj X} (hp : p.Epic) (hd : 0 ≤ d) :
    |S.deg (i.c (X ⊗ₒ g.U.quot)) - g.B.rank * S.deg (v.reduce 0 d (i.c X))| ≤
      C.rank * (ε * g.B.rank) := by
  rw [← S.deg_iso (i.tc.mul ..)]
  have := image_torsion hr g
  have u := reduce_est (i.exactC.map_epic hp) (i.exactC.map_epic g.U.proj_epic) v d hd
  rw [image_rank hr, image_rank hr] at u
  exact u.trans (mul_le_mul_of_nonneg_left h (R.rank_nonneg _))

public theorem Gauge.Approx.bounds (h : g.Approx i v d ε) (hd : 0 ≤ d) :
    (v.weight * d - ε) * g.B.rank ≤ S.deg (v.reduce 0 d (i.c g.U.quot)) ∧
      S.deg (i.c g.U.quot) ≤ (v.weight * d + ε) * g.B.rank := by
  have := image_torsion hr g
  have s := (IsBoundedSize.degree S).toIsTorsionSize
  have b := s.le_of_epic ((v.reduce_rightExact 0 d).map_epic (i.exactC.map_epic g.U.proj_epic))
  rw [v.deg_reduce 0 d (i.c g.B.obj), width, sub_zero, max_eq_left hd,
    image_rank hr] at b
  have a := s.le_of_epic (v.proj_epic 0 d (i.c g.U.quot))
  rw [v.shift_obj, s.tensor_right, v.rk_line, one_mul] at a
  unfold Gauge.Approx at h
  dsimp only at h
  constructor
  · linarith
  · linarith

end OAI.NumberTheory.Langlands.FundamentalCurve
