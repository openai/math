module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth.StampRead
public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.SeatSpan
import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Change.SeatLink
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth.StampTest
import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Change.SeatChangeBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Link.Tracks
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SubSat

/-!
# Cohomology comparison reduces to matching stamp generators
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

variable {I : Type} [Finite I] {z : I} {V : T.Screen z}
    {t : Seat V.F} (b' : V.Booth t) [V.R.Coherent] [LengthComplete t.H]
    {m : BasedTMap U.F V.F}
    [Serre.Available.{0}] [Film.Studio] [(b.film A).Ready] [(b'.film A).Ready]

theorem matches_across (g : Seat.Change s t m)
    {Z} (hZ : U.F.MinusGenerates Z)
    (f : (T.prod J).Emb (T.prod I)) (hf : U.Across V f m)
    (hΓ : ∀ ⦃w⦄ (hw : 0 < w) ⦃X⦄ (p : (T.prod J).pred X),
      A.Γ z hw.le (f p) = f (A.Γ y hw.le p))
    (dark : ∀ (X) (u) (_ : u ∈ Z) ⦃w⦄ (hw : 0 < w),
      ∃ p, b.Stamp A hw ((U.bundle X).dark u) p ∧
        b'.Stamp A hw (m.sub ((U.bundle X).dark u)) (f p)) :
    U.Matches V (Film.edit (b.film A)).c (Film.edit (b'.film A)).c g := by
  let a := g.link (b.film A) (b'.film A)
  apply Film.Studio.compare a
  have aux {X} {S : Sb (U.bundle X).obj}
      (h : ∀ w : Wide, ∃ p, b.Stamp A w.2 S p ∧ b'.Stamp A w.2 (m.sub S) (f p)) :
      a.paired.mem ((s.ciso X).inv.push S) := by
    have aux (w : Wide) : ∃ v, b.Stamp A w.2 S (U.see (s.cut v)) ∧
        b'.Stamp A w.2 (m.sub S) (V.see (t.cut (g.send v))) := by
      obtain ⟨p,hp,hp'⟩ := h w
      obtain ⟨v,rfl⟩ := hp.lift
      refine ⟨v,hp,?_⟩
      rw [g.cut_send b.seat b'.seat, hf]
      exact hp'
    choose v hv hv' using aux
    exact g.paired _ _ S v (hit_of_stamp v hv) (hit_of_stamp _ hv')
  intro X P
  rw [← a.paired_def]
  refine Seat.span b.seat hZ a.paired ?_ (fun X u hu => aux fun w => dark X u hu w.2) P
  intro X x hx
  refine aux fun w => ⟨_, b.stamp_Γ A w.2 hx, ?_⟩
  rw [m.sub_sat hx, ← hΓ w.2, ← hf]
  exact b'.stamp_Γ A w.2 (m.rational_cut hx)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth
