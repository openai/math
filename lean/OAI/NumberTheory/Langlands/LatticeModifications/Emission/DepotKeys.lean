module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Ignition
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.SendOff
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise
public import OAI.NumberTheory.Langlands.EmissionGather
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.FaceLab
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Eligibility conditions for primitive moves of the depot
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory Filter Topology
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable (D : Depot K)
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {m : S.Records} {n : T.Records} {r : ℝ}

namespace Years
variable (x U p s)

/-- Licensed from some deck. -/
def Grown (F : Face) (m : S.Records) := ∃ d, x.Age U p s d F m

structure Incl (F : Face) (m n : S.Records) (r : ℝ) : Prop where
  src : x.Grown U p s F m
  tgt : x.Grown U p s F n
  aug : Theme.Records.Augment U F m F n r

end Years

namespace Depot
variable (x U p s)

abbrev Venue (F : Face) (m : S.Records) := (D.fleet U x).hall F m
abbrev incl (F : Face) (m n : S.Records) := (D.fleet U x).incl F m n
abbrev enter (F G : Face) (m : S.Records) := (D.fleet U x).enter F G m

/-- Eligible entry. -/
structure Gate (F G : Face) (m : S.Records) : Prop where
  le : F ⊆ G
  slots : F.slots = G.slots
  src : x.Grown U p s F m
  tgt : x.Grown U p s G m
  admits : (D.Venue U x G m).P.Admits (orth F) (F.route G)

variable {U}
abbrev echo (f : V.Reindex U) (F : Face) (m : S.Records) :=
  (D.twice x f).move F m (m.pull f)

variable {x}
abbrev emit (k : Shift x b y) (F : Face) (m : S.Records) (n : T.Records) :=
  (D.send k).move F m n

end Depot

structure Shift.Air (k : Shift x b y) (p : x.Buttons) (q : y.Buttons) (s : ℕ → ℕ)
    (F : Face) (m : S.Records) (n : T.Records) (r : ℝ) : Prop where
  ignited : k.Ignited p q
  src : x.Grown U p s F m
  tgt : y.Grown V q s F n
  links : k.Links m n
  rate : m.Rate b.reindex n F r

omit [Serre.Available] in
lemma Years.Age.grown {d} (h : x.Age U p s d F m) : x.Grown U p s F m :=
  ⟨d,h⟩

omit [Serre.Available] in
lemma Years.Grown.refl (h : x.Grown U p s F m) : x.Incl U p s F m m 1 :=
  ⟨h,h,.self _ le_rfl rfl⟩

lemma Years.Grown.gate (h : x.Grown U p s F m) (D : Depot K) : D.Gate U x p s F F m := by
  refine ⟨le_rfl,rfl,h,h,?_⟩
  rw [Face.route_self]
  exact Lab.Chart.admits _ (Lab.Route.enters_id _)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
