module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Tracks
public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Change.SeatChangeBasic
public import OAI.NumberTheory.Langlands.TensorFactorAPI.FactorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Transport of the horizontal seat
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

namespace Scene
open Seat.Change


variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {x : I} {y : J}
    {L M : T.Level} {a b : Mode} {S : Scene x L a} {U : Scene y M b}
    {m : Move T x y} {hl : L ≤ M} {ha : a ≤ b} {f : BasedTMap S.F U.F}
    (h : S.Good) (k : U.Good) (hf : S.Tracks U hl ha m f)

include h k hf

theorem Tracks.matchCut {X} (p : Sb (S.seat.wire X)) :
    ∃ q, ((matchIso S.seat U.seat f).app X).hom.push ((S.seat.i.seq f.cT).sub p) =
      U.seat.i.sub q ∧ f.cut (S.seat.cut p) = U.seat.cut q := by
  have hz : U.R.deg (f.sub (S.seat.sub p)).obj = 0 := by
    rw [BasedAddMap.sub,U.R.deg_push_of_monic (f.ciso X).hom_monic, AF.sub,
      U.R.deg_range_of_monic (f.exactC.map_monic (Sb.incl_monic _)), hf.deg,h.seat.deg_sub,mul_zero]
  obtain ⟨q,eq⟩ := k.seat.exists_sub hz
  refine ⟨q, ?_, ?_⟩
  · simp only [Seat.sub,BasedAddMap.sub,f.exactC.sub_push] at eq
    rw [matchIso_hom]
    change Mor.push _ ((S.seat.i.toAF.seq f.c).sub p) = _
    rw [h.seat.exact.seq_sub,Mor.seq_push,Mor.seq_push, ←eq, ← Mor.seq_push]
    simp
  · rw [← U.seat.fiber_sub, eq, BasedAddMap.sub, (f.bundle _).fiber_push, f.fiber_sub,
      S.seat.fiber_sub]
    rfl

theorem Tracks.horizontal [TensorFactorAPI.{0}] :
    Nonempty (Seat.Change S.seat U.seat f) := by
  let i := matchIso S.seat U.seat f
  obtain ⟨j,a,b,ex,eq⟩ := TensorFactorAPI.factor h.seat.dense (g := S.seat.i.seq f.cT)
    (h.seat.exact.seq f.exactC) k.seat.exact k.seat.faithful i.symm (by
      intro X p
      obtain ⟨q,r,_⟩ := hf.matchCut h k p
      exact ⟨q,by
        rw [← r,← Mor.seq_push]
        simp [i]⟩)
  refine ⟨j,AF.scales_one_iff.mpr ⟨ex,?_⟩,b.symm,a.symm,?_⟩
  · intro X
    rw [← k.seat.rk_i, ← h.seat.rk_i]
    exact (U.R.rk_iso (b.app X)).trans
      ((U.R.rank_iso (f.fiber.app (S.seat.i X))).trans (hf.rank _))
  · intro X
    have he : (U.seat.i.iso (a.app X)).trans (b.app (S.seat.wire X)) = (i.app X).symm :=
      IsoA.ext (eq X)
    rw [← Mor.seq_assoc]
    change ((U.seat.i.iso (a.app X)).trans (b.app (S.seat.wire X))).inv ≫ₐ _ = _
    rw [he]
    simp [i,matchIso_hom]

end Scene
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
