module

public import OAI.NumberTheory.Langlands.OnWires
public import OAI.NumberTheory.Langlands.WireSys.Sub.Intertwine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong.NeutralEmb
public import OAI.NumberTheory.Langlands.WireSys.EmbOver.ActOver
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ResolutionRegular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongIso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts

/-!
# Lifting base extension to resolutions

Here the extended base can have new wires. Maps go across wires via
restriction along the induced functor on neutrals.
-/

namespace OAI.NumberTheory.Langlands.WireSys.Sub

public section

open ArithmeticIntersections Arith

variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor]
  {m : Map R S} (s : m.Strong)
  {U : R.wires.Sub} {V : S.wires.Sub}

/-- Lift of a base extension on systems of cuts. -/
abbrev LiftAcross (H : U.sys.ArithModel) (K : V.sys.ArithModel)
    (f : s.wireEmb.Maps U V)
    (l : BasedMap H.F (s.neutral.seq K.F)) : Prop :=
  H.Lifts (K.onWires s.neutral) (s.wireEmb.restrictSub f).toEmb l.toBasedTMap

theorem lifts_across (f : s.wireEmb.Maps U V) :
    U.arithModel.Lifts (V.arithModel.onWires s.neutral)
      (s.wireEmb.restrictSub f).toEmb s.neutralBased.toBasedTMap :=
  fun _ _ => rfl

variable
  {c c' : Bool}

theorem liftAcross [R.Coherent] [S.Coherent] [BasedLiftAPI c]
    {H : U.sys.ArithModel} {K : V.sys.ArithModel}
    (v : U.Describes c H) (w : V.Describes c' K) (f : s.wireEmb.Maps U V) (hc : c ≤ c') :
    ∃ l, LiftAcross s H K f l := by
  refine v.full.exists_lift_map v.generates (K.onWires s.neutral)
    (fun ht => w.complete (show c' = ⊤ from top_unique (show true ≤ c' from ht ▸ hc)))
    (s.wireEmb.restrictSub f).toEmb ?_
  intro X p _
  rw [v.d_eq]
  refine (w.d_eq ((s.wireEmb.restrictSub f) p)).trans ?_
  have d : s.neutralBased.CutExact := fun A t => s.d A t
  exact s.neutralBased.d_cut d (U.arithModel.cut p)

variable {H : U.arithModel.Resolution} {K : V.arithModel.Resolution}
theorem realize_liftAcross [BasedUniqueAPI]
    (v : H.Valid c) (w : K.Valid c') {f : s.wireEmb.Maps U V} {l}
    (hl : LiftAcross s H.toArithModel K.toArithModel f l) :
    Nonempty ((l.seq (K.realize.restrict s.neutral)).toBasedTMap.Iso
      (H.realize.seq s.neutralBased).toBasedTMap) :=
  v.iso (hl.scaled.seq (w.scaledLift_realize.onWires_id s.neutral))
    (v.scaledLift_realize.seq (lifts_across s f).scaled)

theorem strong_liftAcross [BasedUniqueAPI]
    (v : H.Good c) (w : K.Good c') {f : s.wireEmb.Maps U V} {l}
    (hl : LiftAcross s H.toArithModel K.toArithModel f l) :
    l.Strong := by
  obtain ⟨i⟩ := realize_liftAcross s v.toValid w.toValid hl
  have j : MapIso (l.toMap.seq K.realize.toMap) (H.realize.toMap.seq m) := i.toIso
  exact (Map.strong_seq_iff _ _ w.strong).mp
    ((MapIso.strong_iff j).mpr (v.strong.seq s))

theorem strong_liftIncl [BasedUniqueAPI]
    {W : R.wires.Sub} {L : W.arithModel.Resolution}
    (v : H.Good c) (w : L.Good c') {h : U ≤ W} {l}
    (hl : LiftIncl H.toArithModel L.toArithModel h l) :
    l.Strong := by
  obtain ⟨i⟩ := realize_liftIncl v.toValid w.toValid hl
  have j : MapIso (l.toMap.seq L.realize.toMap) H.realize.toMap := i.toIso
  exact (Map.strong_seq_iff _ _ w.strong).mp ((MapIso.strong_iff j).mpr v.strong)

end
end OAI.NumberTheory.Langlands.WireSys.Sub
