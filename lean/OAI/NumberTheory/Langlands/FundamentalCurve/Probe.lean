module

public import OAI.NumberTheory.Langlands.PointReading
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Probes and spectator scaling

A probe on an arithmetic category is a reading that on bundles is proportional to rank.
Often it also satisfies the spectator scaling property: tensor by a bundle scales by
the bundle rank. We do not assume this in `IsProbe` itself.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {a : R.C → ℝ} {c : ℝ} {X Y Z : R.C}

/-- A reading scaled on bundles. -/
structure IsProbe (a : R.C → ℝ) (c : ℝ) : Prop where
  read : IsReading a
  bundle (X : R.C) [IsBundle X] : a X = c * R.rk X

/-- The spectator scaling property. -/
def Spectator (a : R.C → ℝ) : Prop :=
  ∀ X B : R.C, ∀ [IsBundle B], a (X ⊗ₒ B) = a X * R.rk B

namespace IsProbe

variable (h : IsProbe a c)
include h

theorem unit : a (tUnit R.C) = c := by
  rw [h.bundle, R.rk_unit, mul_one]

theorem weight_nonneg : 0 ≤ c :=
  (h.read.nonneg _).trans_eq h.unit

theorem apply_bundle (A : R.Bundle) : a A.obj = c * A.rank :=
  (h.bundle A.obj).trans (congrArg _ (R.rank_iso A.iso))

theorem le_cover [IsBundle X] {p : Mor X Y} (hp : p.Epic) : a Y ≤ c * R.rk X :=
  (h.read.epic_le hp).trans_eq (h.bundle X)

theorem vanish (hc : c = 0) (Y : R.C) : a Y = 0 := by
  obtain ⟨X, p, hX, hp⟩ := R.cover' Y
  have : IsBundle X := ⟨hX⟩
  refine le_antisymm ?_ (h.read.nonneg _)
  simpa [hc] using h.le_cover hp

theorem rk_le (Y : R.C) : c * R.rk Y ≤ a Y := by
  obtain ⟨X, p, hX, hp⟩ := R.cover' Y
  have : IsBundle X := ⟨hX⟩
  have e : ShortExactA p.ker.incl p := ⟨p.ker.incl_monic, p.exact_ker, hp⟩
  have b := h.read.short_le e
  rw [h.bundle, h.bundle, R.rk_exact e, mul_add] at b
  exact le_of_add_le_add_left b

theorem add [IsBundle X] [IsBundle Y] [IsBundle Z] {f : Mor X Y} {g : Mor Y Z}
    (e : ShortExactA f g) : a Y = a X + a Z := by
  rw [h.bundle Y, h.bundle X, h.bundle Z, R.rk_exact e, mul_add]

theorem rkArrow_short [IsBundle X] [IsBundle Y] [IsBundle Z]
    {f : Mor X Y} {g : Mor Y Z} (e : ShortExactA f g) : rkArrow a f = a X :=
  add_right_cancel ((h.read.rk_add e.exact e.epic).trans (h.add e))

end IsProbe

namespace Spectator

variable (s : Spectator a) (r : IsReading a)
include s r

theorem left (B X : R.C) [IsBundle B] : a (B ⊗ₒ X) = R.rk B * a X := by
  rw [r.iso (tBraid B X), s, mul_comm]

theorem probe : IsProbe a (a (tUnit R.C)) where
  read := r
  bundle B _ := (r.iso (tLUnit B)).symm.trans (s _ _)

theorem rkArrow_wr (f : Mor X Y) (B : R.C) [IsBundle B] :
    rkArrow a (f ▷ₐ B) = rkArrow a f * R.rk B := by
  refine (r.rk_precomp (R.rightExact_right B) f).symm.trans ?_
  change a (Y ⊗ₒ B) - a (_ ⊗ₒ B) = _
  rw [s, s, rkArrow, sub_mul]

theorem rkArrow_wl (B : R.C) [IsBundle B] (f : Mor X Y) :
    rkArrow a (B ◁ₐ f) = R.rk B * rkArrow a f := by
  refine (r.rk_precomp (R.rightExact_left B) f).symm.trans ?_
  change a (B ⊗ₒ Y) - a (B ⊗ₒ _) = _
  rw [s.left r, s.left r, rkArrow, mul_sub]

omit s r in
theorem left_iff (r : IsReading a) :
    Spectator a ↔ ∀ B X : R.C, ∀ [IsBundle B], a (B ⊗ₒ X) = R.rk B * a X :=
  ⟨fun s => s.left r, by intro h X B _; rw [r.iso (tBraid X B), h, mul_comm]⟩

end Spectator

end OAI.NumberTheory.Langlands.FundamentalCurve
