module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Growth
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage

/-!
# Forward transport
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

abbrev resizeIncludes :=
  let A := (x.resize a).stage U
  let B := (x.resize b).stage U
  (A.hedge m F).Includes (M := A.machine m) (R := (A.machine m).R) (B.hedge m F)

/-- The inclusion of seed choices (hedge in both scenes). -/
theorem Growth.includes {x : Years K S} {U : UFrame I} {a b : x.Layouts}
    (h : x.Growth U a b) (F : Face) (m : S.Records) :
    x.resizeIncludes U a b F m :=
  let j := Hedge.Includes.refl (((x.resize a).stage U).hedge m F)
  ⟨rfl, j.kit, le_rfl, h.roles, h.region, j.covers, j.guard⟩

open scoped ZeroObject Classical in
/-- Assignment to literal included seeds in a larger layout (with zero fallback). -/
def enlargeRep : ((x.resize a).scene U F m).seed.Rep
    ((x.resize b).venue U c F m).C.Obj :=
  if h : x.resizeIncludes U a b F m then
    (((x.resize b).scene U F m).gen c).pre (h.seeds F.plainHead.eff)
  else ⟨fun _ => 0, fun _ => 0⟩

theorem enlargeRep_eq (h : x.Growth U a b) :
    x.enlargeRep U a b c F m =
      (((x.resize b).scene U F m).gen c).pre ((h.includes F m).seeds F.plainHead.eff) :=
  dite_eq_left (h.includes F m)

/-- Transport to a larger layout. -/
@[instance_reducible]
def enlarge : ((x.resize a).venue U c F m).C ⟶ ((x.resize b).venue U c F m).C :=
  ((x.resize a).scene U F m).enter c ((x.resize b).venue U c F m)
    (.id _) (x.enlargeRep U a b c F m)

end Years

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
