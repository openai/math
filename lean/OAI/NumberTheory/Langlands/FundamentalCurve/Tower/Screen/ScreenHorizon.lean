module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.SeatBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Laws

/-!
# Horizontal readout
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac


variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y : J} {U : T.Screen y} {s : Seat U.F}

theorem horizon [T.ProductLaws] {L : T.Level} (h : U.Shows L) (hd : U.Degree)
    (hs : s.Good) {X} (p : (T.prod J).pred X) :
    (∃ V, U.see (s.cut V) = p) ↔
      (T.stages (fun _ => L)).mem p ∧ (T.const y).mem p := by
  rw [← h, ← ProductLaws.d_eq_zero]
  constructor
  · rintro ⟨V,rfl⟩
    exact ⟨⟨_,rfl⟩, (hd _).symm.trans (hs.clear_cut V)⟩
  · rintro ⟨⟨x,rfl⟩,hx⟩
    obtain ⟨V,rfl⟩ := hs.exists_cut ((hd x).trans hx)
    exact ⟨V,rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen
