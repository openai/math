module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Schedule
public import OAI.NumberTheory.Langlands.FundamentalCurve.StabCompat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.GalCompatible
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelArtin
public import OAI.NumberTheory.Langlands.PlacesRestrict
public import OAI.NumberTheory.Langlands.FinPlace.Prime

/-!
# Field-level orbits

O15:orbits, O14:window. Read `Platform` together with `Timetable`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower Level Set

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {W : WireClass B.R} {U : B.R.wires.Sub} (D : Carriage T W U)

namespace Carriage

variable [B.Valid] [T.Valid] [HaveStabCompat]
    {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

def dispatch (x : PlacePt T.K) : W.spec U := D.q x.asCompactPt.point

def sector (v : Place F) : Set (W.spec U) :=
  D.dispatch '' placeFiber T.K ι v

/-- At field F (D.H = KF), the full labels descend to label the
flow orbits: one compact orbit per place in each locus.
For wandering, the Schedule gives the line description, for every
flow orbit, and nonemptiness. -/
structure FieldSchedule : Prop where
  sectors (p) :
    W.locus U p =
    ⋃ (v : Place F) (_ : Place.ratEquiv (v.restrict (algebraMap ℚ F)) = p), D.sector ι v
  descends (v x) : D.dispatch x ∈ D.sector ι v ↔ x.place ι = v
  inhabited (v) : (D.sector ι v).Nonempty
  compact (v) : IsCompact (D.sector ι v)
  orbit {v x} : x ∈ D.sector ι v → range (D.flow · x) = D.sector ι v
  period {v x} : x ∈ D.sector ι v → ∀ t, D.flow t x = x ↔ t ∈ v.times

open _root_.NumberField GalCompact

/-- At finite Galois field E, exact stabilizers under the joint
action. Time and Galois component written in level coordinates. -/
structure ArtinSchedule (E : GField) : Prop where
  finite {v : FinPlace E} {x} : x ∈ D.sector E.base v → ∀ z, D.act z x = x ↔
    ∃ i : ℤ, z.1.toAdd = i * logPrime v.p ∧ v.IsFrobPow (artin T.K E z.2) i
  infinite {v : InfinitePlace E} {x} : x ∈ D.sector E.base v →
    ∃ c : E.G, ComplexEmbedding.IsConj v.embedding c ∧
      ∀ z, D.act z x = x ↔ artin T.K E z.2 = 1 ∨ artin T.K E z.2 = c

end Carriage

/-- In a Galois overfield, the subgroup fixing F (defined by
projection from absolute). -/
def fixedSub (F : LField) (E : GField) : Subgroup E.G :=
  F.U.toSubgroup.map E.proj

variable [B.Valid] [T.Valid] (T) [HaveStabCompat]

structure Platform : Prop extends Timetable T where
  fieldSchedule {W : _} {U : _} {D : Carriage T W U}
      {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
    D.Ready → D.H = (KF T.K ι).toSubgroup → D.FieldSchedule ι
  artinSchedule {W : _} {U : _} {D : Carriage T W U} (E : GField) :
    D.Ready → D.H = (KF T.K E.base).toSubgroup → D.ArtinSchedule E

  -- Availability. The cut system in any case is recovered from
  -- D.H by Ready.fixed.
  rational : Rides T WireClass.all B.D.sub ⊤
  rational_top : (KF T.K (.id ℚ)).toSubgroup = ⊤

  -- All number fields LField, and GField as overfields.
  overfield (F : LField) : ∃ E : GField, F ≤ E.toLField
  fixed (F : LField) (E : GField) (h : F ≤ E.toLField)
      {W : WireClass B.R} :
    Boards W (B.artin E) →
    Rides T W (fixedSystem (B.artin E) (fixedSub F E)) (KF T.K F.base).toSubgroup

  -- Galois directly. See LiftSchedule.routes.boards for the all-wires case.
  artin_level (E : GField) :
    (B.artin E).IsLevel ∧
    T.Proj (B.artin E) (TimeGroup.map (GalCompact.artin T.K E))
  artin_ker (E : GField) :
    (KF T.K E.base).toSubgroup = (GalCompact.artin T.K E).toMonoidHom.ker
  artin (E : GField) {W : WireClass B.R} : Boards W (B.artin E) →
    Rides T W (B.artin E).D.sub (KF T.K E.base).toSubgroup


class HavePlatform : Prop extends HaveTimetable, HaveStabCompat where
  platform {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B) [T.Valid] : Platform T

end OAI.NumberTheory.Langlands.FundamentalCurve
