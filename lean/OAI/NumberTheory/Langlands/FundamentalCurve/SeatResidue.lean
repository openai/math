module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Seat
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointClearAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Recital

import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.SeatBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat

/-! # Getting the residue functor from gap identification on wires -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open scoped Ac
open ArithmeticIntersections Arith

private theorem sub_equal {C D : Ac.{0}} [Abel C] [Abel D] [Measured D]
    {F : AF C D} (h : F.RightExact)
    {a : C → ℝ} (ha : ∀ X, len D (F X) = a X)
    {X : C} {U V : Sb X} (hu : readGap a U V = 0) (hv : readGap a V U = 0) :
    F.sub U = F.sub V := by
  rw [← funext ha, gap_read (len D) h] at hu hv
  apply le_antisymm <;> apply gap_eq_zero.mp <;>
    rw [gap_eq] <;> assumption

namespace Seat.Good
variable {R : Arith} {W : Ac.{0}} [Tensor W]
    {F : TFun W R.B} {s : Seat F} (hs : s.Good)
    {x : Point R}
    {g : ∀ {X}, (F.bundle X).Cut → (F.bundle X).Cut → ℝ}
    (h : Recital F 1 g x)

include hs h

public theorem exists_universal [ClearAPI]
    (gen : F.FormGenerates false)
    (he : ∀ X u, (F.bundle X).Rational u →
      ∃ v, g u (s.cut v) = 0 ∧ g (s.cut v) u = 0) :
    Nonempty (UniversalSpec s.i x) := by
  refine ClearAPI.universal s.emb s.wire F.toAF s.iso.app x
    ⟨hs.exact, fun X => hs.scales.len_eq X, fun _ _ => hs.closed _⟩ hs.dense gen ?_
  intro X u hu
  obtain ⟨v, h₀, h₁⟩ := he X u hu
  have cv := hs.clear_cut v
  have hv := cv.asRat
  exact ⟨_,cv,sub_equal x.rep.rightExact x.len_rep
    ((h.gap hu hv).trans h₀) ((h.gap hv hu).trans h₁)⟩

public theorem universal_cut (F₀ : UniversalSpec s.i x)
    {X : W} {u : (F.bundle X).Cut} (hu : (F.bundle X).Rational u)
    {v : Sb (s.wire X)} (h₀ : g u (s.cut v) = 0) (h₁ : g (s.cut v) u = 0) :
    F₀.F.sub ((F.bundle X).sat u) = F₀.F.sub (s.sub v) := by
  have hv := (hs.clear_cut v).asRat
  rw [← hs.sat_cut]
  exact sub_equal F₀.rightExact F₀.len_eq ((h.gap hu hv).trans h₀) ((h.gap hv hu).trans h₁)

end Seat.Good
end OAI.NumberTheory.Langlands.FundamentalCurve
