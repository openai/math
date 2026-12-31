module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Edge
public import OAI.NumberTheory.Langlands.Funnel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BundleStrict
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Core
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic

/-!
# Wrapping to hard wire
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level} {X : B.R.N}

@[expose] public section

structure Cuff (S : L.H.B) where
  tag : B.R.NG
  wrap : IsoA (L.H.gen S) (L.wire tag).gen
  ok : Bundle.StrictIso S (L.wire tag) wrap

namespace Cuff

abbrev spool {S : L.H.B} (i : Cuff S) := Spool.hard L i.tag

def pull {S V : L.H.B} (i : Cuff S) (j : IsoA V S) : Cuff V :=
  ⟨i.tag,(L.H.gen.iso j).trans i.wrap,
    (Bundle.strictIso_mapIso _ _ (L.H.obj.iso j)).trans i.ok⟩

end Cuff

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lip

open FundamentalCurve Tower Level
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level}
variable {X : B.R.N}

@[expose] public section

abbrev pit (A : L.Funnel X) : L.H.B := edge A.arrow

def pipe (A : L.Funnel X) (i : Cuff A.slot) :
    Mor (L.wire X).gen i.spool.gen :=
  A.ga ≫ₐ i.wrap.hom

def rootIn (A : L.Funnel X) (j : Cuff A.pit) :
    Mor j.spool.gen (L.wire X).gen :=
  j.wrap.inv ≫ₐ L.H.gen.map (enter A.arrow)

lemma pipe_strict (A : L.Funnel X) (i : Cuff A.slot) :
    (L.wire X).Strict i.spool.h (A.pipe i) :=
  (Bundle.strict_map ..).seq i.ok.hom

lemma rootIn_strict (A : L.Funnel X) (j : Cuff A.pit) :
    j.spool.h.Strict (L.wire X) (A.rootIn j) :=
  j.ok.inv.seq (Bundle.strict_map ..)

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lip
