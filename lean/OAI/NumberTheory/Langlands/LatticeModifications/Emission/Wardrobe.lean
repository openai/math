module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryPoints

/-!
# Year wardrobe change
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

open Supply Lab

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {m : S.Records} {n : T.Records}

structure Year.Costume {R : Script} (a : Year K R) where
  rolesSeed : Set ℕ
  rolesTest : Set ℕ
  regionSeed : a.bench.S.Region
  regionTest : a.bench.S.Region

structure Wardrobe (x : Years K S) where
  atYear (i) : (x i).Costume

namespace Wardrobe

@[instance_reducible]
def same (x : Years K S) : Wardrobe x where
  atYear i := ⟨(x i).rolesSeed,(x i).rolesTest,(x i).regionSeed,(x i).regionTest⟩

variable (r : Wardrobe x)

@[instance_reducible]
def out : Years K S :=
  fun i => { x i with
    rolesSeed := (r.atYear i).rolesSeed
    rolesTest := (r.atYear i).rolesTest
    regionSeed := (r.atYear i).regionSeed
    regionTest := (r.atYear i).regionTest }

@[instance_reducible]
def pull (f : J → I) : Wardrobe (x.pull f) :=
  ⟨fun j => r.atYear (f j)⟩

abbrev Includes (U : UFrame I) (F) (m : S.Records) (G) (n : S.Records) :=
  (x.lot U F m).hedge.Includes (M := x.machine m) (R := (x.machine n).R) (r.out.lot U G n).hedge

structure Loan (U : UFrame I) (c : Seal.Mode) (F : Face) (m : S.Records)
    (G : Face) (n : S.Records) (a : ℝ)
    (w : (x.venue U c F m).C ⟶ (r.out.venue U c G n).C) : Prop where
  includes : r.Includes U F m G n
  passport : (x.venue U c F m).Passport (r.out.venue U c G n) (F.route G) a w
  gen : Nonempty (((x.scene U F m).gen c).post w.h ≅
    ((r.out.scene U G n).gen c).pre (includes.seeds F.plainHead.eff))

@[instance_reducible]
def change (t : Wardrobe y) (c : Calendar x b y) (F : Face) (m : S.Records) (n : T.Records) :
    Projector (r.out.lot U F m) (t.out.lot V F n) b :=
  ⟨c.scope m n⟩

end Wardrobe
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
