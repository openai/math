/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Bill
public import OAI.NumberTheory.RankCircuits.SQ.Rate
public import OAI.NumberTheory.RankCircuits.Lens.Stability

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees


/-- The single-cut transfer theorems (proved separately). -/
class Passage : Prop where
  forward {z : Station} (k : Setup z) {s : Slot} (hs : s.Good k.f)
      {x} (hx : k.f.Mod x) {U}
      (ha : k.f.Mod (min ((k.body s x).d U : ℝˢ) 0)) :
    ((k.body s x).d U ≤ₐ[k.f.v] (z.slot s x k.base).d U) ∧
      z.Stable s k.f U
  strong {z : Station} (k : Setup z) {s : Slot} (hs : s.Good k.f)
      {x} (hx : k.f.Mod x) {U} (hu : z.Stable s k.Ω U)
      (ha : k.f.Mod ((z.slot s x k.base).d U)) :
    (k.body s x).d U =ₐ[k.f.v] (z.slot s x k.base).d U

namespace Setup

variable {z : Station} (k : Setup z) {s : Slot} {x : ℝˢ}

variable (hs : s.Good k.f) (hx : k.f.Mod x)
include hs hx

theorem mod_base_vol : k.f.Mod (z.slot s x k.base).vol := by
  have m : s.Mod z.u := by trop
  have y : z.u.Mod x := by trop
  trop [k.base_vol_upper m y,k.base_vol_lower (s := s) (by trop) y]

variable [Passage]

/-- Reverse comparison (equality) on strongly stable cuts. -/
theorem body_strong {U} (hu : z.Stable s k.Ω U)
    (ha : k.f.Mod ((z.slot s x k.base).d U)) :
    (k.body s x).d U =ₐ[k.f.v] (z.slot s x k.base).d U :=
  Passage.strong k hs hx hu ha

theorem body_le {U} (ha : k.f.Mod ((k.body s x).d U)) :
    (k.body s x).d U ≤ₐ[k.f.v] (z.slot s x k.base).d U :=
  (Passage.forward k hs hx (by trop only [ha])).1

/-- Affordability forces stability. -/
theorem body_stable {U} (ha : k.f.Mod ((k.body s x).d U)) :
    z.Stable s k.f U :=
  (Passage.forward k hs hx (by trop only [ha])).2

theorem body_vol :
    (k.body s x).vol =ₐ[k.f.v] (z.slot s x k.base).vol := by
  rw [← Bundle.d_top, ← Bundle.d_top]
  exact k.body_strong hs hx StableFor.top (by rw [Bundle.d_top]; exact k.mod_base_vol hs hx)

theorem body_vol_lower :
    -(s.mu * s.nu) + x * s.nu ≤ₐ[k.f.v] (k.body s x).vol := by
  trop only [k.body_vol hs hx,
    k.base_vol_lower (s := s) (x := x) (by trop) (by trop)]

theorem body_vol_upper :
    (k.body s x).vol ≤ₐ[k.f.v] k.tax s + x * s.nu := by
  trop only [k.body_vol hs hx, k.base_vol_upper (s := s) (x := x) (by trop) (by trop)]

/-- Unconditional in the cut (even unaffordable). -/
theorem body_upper (U) :
    (k.body s x).d U ≤ₐ[k.f.v] k.tax s + max x 0 * s.nu := by
  by_cases h : k.f.Mod (min ((k.body s x).d U : ℝˢ) 0)
  · trop only [(Passage.forward k hs hx h).1, k.base_upper (x := x) (by trop) (by trop) U]
  · trop only [h]

theorem mod_of_body {U} (ha : k.f.Mod ((k.body s x).d U)) :
    k.f.Mod ((z.slot s x k.base).d U) := by
  trop [k.body_le hs hx ha,k.base_upper (x := x) (by trop) (by trop) U]

end Setup

end OAI.NumberTheory.RankCircuits.SQ
