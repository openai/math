module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowRoll
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.RankPP.RankLip

/-!
# Tax via a common target
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Roll

open scoped Ac

variable {C : Ac} [Tensor C] {S : WireSys C} {T : C}
variable {Ω : Type*} {q : Ω → RankPP C}

/-- Cost comparison in a common target, at z. Reads the target via
a homomorphism (`side`); reads clear wide predicates by a forward
map (`slot`). -/
structure Meter (R : Roll S T q) (z : Ω) where
  target : RankPP C
  m : ℝ
  pos : 0 < m
  side : (q z).toRawPP.Hom target.toRawPP
  rk_side {X} (u : (q z).pred X) : rk (side u) = rk u * m
  slot {X} : S.pred (X ⊗ₒ R.W) → target.pred X
  tax {X} (x) (u : (q z).pred X) : R.tax z x u = gap (slot x) (side u) / m
  sup {X} {x y : S.pred (X ⊗ₒ R.W)} :
    R.H.mem x → R.H.mem y → slot (x ⊔ y) = slot x ⊔ slot y
  map {X Y} (f : Mor X Y) {x} :
    R.H.mem x → slot (S.map (f ▷ₐ R.W) x) = target.map f (slot x)

variable {R : Roll S T q} {X : C}

namespace Meter

variable {z : Ω} (g : R.Meter z)
variable {x y : S.pred (X ⊗ₒ R.W)}

theorem mono (hx : R.H.mem x) (hy : R.H.mem y) (h : x ≤ y) : g.slot x ≤ g.slot y :=
  sup_eq_right.mp ((g.sup hx hy).symm.trans (by rw [sup_eq_right.mpr h]))

theorem inf_le (hx : R.H.mem x) (hy : R.H.mem y) : g.slot (x ⊓ y) ≤ g.slot x ⊓ g.slot y :=
  le_inf (g.mono (R.H.inf hx hy) hx inf_le_left) (g.mono (R.H.inf hx hy) hy inf_le_right)

theorem pre_le {Y} (f : Mor Y X) (hx : R.H.mem x) :
    g.slot (S.pre (f ▷ₐ R.W) x) ≤ g.target.pre f (g.slot x) := by
  rw [← g.target.map_le_iff, ← g.map _ (R.H.pre _ hx)]
  exact g.mono (R.H.map _ (R.H.pre _ hx)) hx (S.map_pre_le ..)

theorem gap_side (u v : (q z).pred X) :
    gap (g.side u) (g.side v) = gap u v * g.m := by
  rw [gap, ← g.side.app_inf, g.rk_side, g.rk_side, gap, sub_mul]

theorem tax_bot : R.tax z x ⊥ = rk (g.slot x) / g.m := by
  rw [g.tax, g.side.app_bot, gap, inf_bot_eq, RankPP.rk_bot, sub_zero]

include g

theorem nonneg (u : (q z).pred X) : 0 ≤ R.tax z x u := by
  rw [g.tax]
  exact div_nonneg (gap_nonneg ..) g.pos.le

theorem shift (u v : (q z).pred X) :
    R.tax z x v ≤ R.tax z x u + gap u v := by
  rw [g.tax, g.tax]
  apply (div_le_iff₀ g.pos).mpr
  rw [add_mul, div_mul_cancel₀ _ g.pos.ne', ← g.gap_side]
  exact gap_triangle ..

end Meter

theorem sound_of_meter (hm : ∀ z, Nonempty (R.Meter z)) : R.Sound where
  sup hx hy z u v := by
    obtain ⟨g⟩ := hm z
    rw [g.tax, g.tax, g.tax, ← add_div, g.side.app_sup, g.sup hx hy]
    exact div_le_div_of_nonneg_right
      ((le_add_of_nonneg_right (gap_nonneg ..)).trans (gap_sup_add_gap_inf ..)) g.pos.le
  inf hx hy z u v := by
    obtain ⟨g⟩ := hm z
    rw [g.tax, g.tax, g.tax, ← add_div, g.side.app_inf]
    exact div_le_div_of_nonneg_right ((gap_mono_left (g.inf_le hx hy) _).trans
      ((le_add_of_nonneg_left (gap_nonneg ..)).trans (gap_sup_add_gap_inf ..))) g.pos.le
  map f _ hx z u := by
    obtain ⟨g⟩ := hm z
    rw [g.tax, g.tax, g.side.app_map, g.map f hx]
    exact div_le_div_of_nonneg_right (g.target.gap_map ..) g.pos.le
  pre f _ hx z u := by
    obtain ⟨g⟩ := hm z
    rw [g.tax, g.tax, g.side.app_pre]
    exact div_le_div_of_nonneg_right ((gap_mono_left (g.pre_le f hx) _).trans
      (g.target.gap_pre ..)) g.pos.le
  shift _ z u v := (hm z).some.shift u v

end OAI.NumberTheory.Langlands.FundamentalCurve.Roll
