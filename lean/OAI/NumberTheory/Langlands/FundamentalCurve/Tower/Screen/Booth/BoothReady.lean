module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.SeatSpan
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth.StampGamma
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth.BoothCapture
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth.StampTest
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Samples

/-!
# Dark stamps suffice for production
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

open Cohom

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y : J} {U : T.Screen y} {s : Seat U.F}
    (b : U.Booth s)
    (A : T.Atlas) [A.Valid]
    [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [ActiveTapeAPI] [OpticAPI]
    [A.Unit] [U.R.Coherent] [LengthComplete s.H]
    [KernelAPI] [PenaltyAPI] [HaveTiltTrick]

theorem ready {Z} (g : U.F.MinusGenerates Z)
    (dark : ∀ (X) (u) (_ : u ∈ Z) ⦃w⦄ (hw : 0 < w),
      ∃ p, b.Stamp A hw ((U.bundle X).dark u) p) :
    (b.film A).Ready := by
  have aux {X} {S : Sb (U.bundle X).obj}
      (h : ∀ w : Wide, ∃ p, b.Stamp A w.2 S p) :
      (b.film A).seen.mem ((s.ciso X).inv.push S) := by
    have aux (w : Wide) : ∃ V, b.Stamp A w.2 S (U.see (s.cut V)) := by
      obtain ⟨p,hp⟩ := h w
      obtain ⟨V,rfl⟩ := hp.lift
      exact ⟨V,hp⟩
    choose V hv using aux
    exact ⟨_,hit_of_stamp V hv⟩
  exact (b.film A).ready_of_seen fun S => Seat.span b.seat g _
    (fun _ _ h => aux fun w => ⟨_, b.stamp_Γ A w.2 h⟩)
    (fun X u hu => aux fun w => dark X u hu w.2) S

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth
