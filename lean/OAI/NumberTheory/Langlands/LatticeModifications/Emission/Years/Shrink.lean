module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Enlarge
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Twirl

/-!
# Transport back to a smaller layout
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT Filter ArithmeticShtukas.Galley _root_.CategoryTheory DG
open scoped Ac

namespace Years

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I : Type}
  {S : Theme I}
variable (x : Years K S) (U : UFrame I) (a b : x.Layouts)
  (c : Seal.Mode) (F : Face) (m : S.Records)
  (ν : ∀ i, (x i).bench.S.Move)

abbrev shrinkTwirls :=
  (((x.resize b).stage U).hedge m F).Twirls
    (((x.resize a).stage U).hedge m F) ν

theorem Shrinkage.twirls {x : Years K S} {U : UFrame I} {a b : x.Layouts}
    {ν : ∀ i, (x i).bench.S.Move}
    (h : x.Shrinkage U a b) (k : x.FitsBack U a b ν) (F : Face) (m : S.Records) :
    x.shrinkTwirls U a b F m ν where
  grown g := ⟨g.usage.enlarge (.of_forall fun _ => le_rfl) le_rfl h.back, g.width, g.bound⟩
  legal g := ⟨g.width, (g.supports.and k).mono (fun i p =>
    (p.1.move (ν i)).mono p.2), .of_forall fun _ => trivial⟩

open scoped ZeroObject Classical in
def shrinkRep : ((x.resize b).scene U F m).seed.Rep
    ((x.resize a).venue U c F m).C.Obj :=
  if h : x.shrinkTwirls U a b F m ν then
    (((x.resize a).scene U F m).gen c).pre (h.seeds F.plainHead.eff)
  else ⟨fun _ => 0, fun _ => 0⟩

theorem shrinkRep_eq (h : x.shrinkTwirls U a b F m ν) :
    x.shrinkRep U a b c F m ν =
      (((x.resize a).scene U F m).gen c).pre (h.seeds F.plainHead.eff) :=
  dite_eq_left h

/-- Backward transport from a larger seed region to a smaller one. -/
@[instance_reducible]
def shrink : ((x.resize b).venue U c F m).C ⟶ ((x.resize a).venue U c F m).C :=
  ((x.resize b).scene U F m).enter c ((x.resize a).venue U c F m)
    (.id _) (x.shrinkRep U a b c F m ν)

end Years

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
