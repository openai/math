module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
public import OAI.NumberTheory.Langlands.Mor.SatMono
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import Mathlib.Tactic.Linarith
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg

/-!
# Reduction preserves saturated monics of bundles
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

/-- Exactness after reduction on bundles. -/
lemma _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.short_reduce_bundle (v : R.Place) (a b)
    {U V W : R.C} [IsBundle U] [IsBundle V] [IsBundle W]
    {f : Mor U V} {g : Mor V W} (h : ShortExactA f g) :
    ShortExactA ((v.reduce a b).map f) ((v.reduce a b).map g) := by
  let F := v.reduce a b
  obtain ⟨e,p⟩ := v.reduce_rightExact a b h.exact h.epic
  refine {exact := e, epic := p, monic := Mor.monic_iff_ker.mpr (R.eq_bot_of_deg_eq_zero ?_) }
  have hs : ShortExactA (F.map g).ker.incl (F.map g) :=
    {monic := Sb.incl_monic _, exact := Mor.exact_ker _, epic := p}
  have r := R.deg_exact ((v.reduce a b).map f).short_factor
  rw [e.range,v.deg_reduce] at r
  have k := R.deg_exact hs
  dsimp [F] at k
  rw [v.deg_reduce,v.deg_reduce,R.rk_exact h] at k
  linarith only [r,k]

lemma _root_.OAI.NumberTheory.Langlands.Mor.SatMono.reduce_monic {U V : R.C} [IsBundle U] [IsBundle V] {f : Mor U V}
    (h : f.SatMono) (v : R.Place) (a b) :
    ((v.reduce a b).map f).Monic := by
  have hs : ShortExactA f f.range.proj :=
    { monic := h.monic, exact := f.exact_range, epic := f.range.proj_epic }
  have := h.bundle
  exact (v.short_reduce_bundle a b hs).monic

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
