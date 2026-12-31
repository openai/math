module

public import OAI.NumberTheory.Langlands.WireSys.Translate

/-! Inclusions between horizontal resolutions. See `ResolutionLift` for existence. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WireSys.Sub

open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor] {U V : R.wires.Sub}

/-- The given based map realizes the inclusion of systems. -/
def IsInclusion (U V : R.wires.Sub) {c c' : Bool}
    (m : BasedMap (U.horiz c).F (V.horiz c').F) : Prop :=
  ∃ h : U ≤ V, (U.horiz c).Lifts (V.horiz c').toArithModel (inclusion h) m.toBasedTMap

variable {c c' : Bool} {m : BasedMap (U.horiz c).F (V.horiz c').F}

theorem IsInclusion.le (h : U.IsInclusion V m) : U ≤ V := h.choose

theorem IsInclusion.cut (h : U.IsInclusion V m) {X : R.N} (p : U.sys.pred X) :
    m.cut ((U.horiz c).cut p) = (V.horiz c').cut (inclusion h.le p) :=
  h.choose_spec p

end OAI.NumberTheory.Langlands.WireSys.Sub
