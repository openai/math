module

public import OAI.NumberTheory.Langlands.WireSys.Sub.IsInclusion.Inclusion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedRecognition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UniqueContinuous

/-!
# Comparing realizations under inclusion

As in `PostIso`; returning actual based comparison for other uses.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WireSys.Sub

open ArithmeticIntersections Arith
variable {R : Arith} [R.NeutralTensor] [BasedUniqueAPI]
variable {V W : R.wires.Sub} {c c' : Bool}
variable {m : BasedMap (V.horiz c).F (W.horiz c').F}

public theorem IsInclusion.realize_iso (h : V.IsInclusion W m)
    (v : (V.horiz c).Valid c) (w : (W.horiz c').Valid c') :
    Nonempty ((m.toBasedTMap.seq (W.horiz c').realize.toBasedTMap).Iso
      (V.horiz c).realize.toBasedTMap) := by
  have hm : (m.toBasedTMap.seq (W.horiz c').realize.toBasedTMap).Affine 1 0 := fun X => by
    rw [one_mul,zero_mul,add_zero]
    exact ((W.horiz c').realize.deg_eq _).trans (m.deg_eq _)
  have hn : (V.horiz c).realize.Affine 1 0 := fun X => by
    rw [one_mul,zero_mul,add_zero]
    exact (V.horiz c).realize.deg_eq _
  refine (BasedTMap.nonempty_iso_iff _ _ v.generates (fun _ => hm.continuousForms)
    (fun _ => hn.continuousForms)).mpr ?_
  intro X q
  obtain ⟨p,rfl⟩ := v.full q
  rw [v.realize_cut, BasedTMap.seq_toBasedAddMap, BasedAddMap.seq_cut, h.cut, w.realize_cut]
  rfl

end OAI.NumberTheory.Langlands.WireSys.Sub
