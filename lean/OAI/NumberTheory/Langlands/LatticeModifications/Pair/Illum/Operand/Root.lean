module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Lens
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Width operand checks

For Exchange authenticity (P4), we care about whether the width
operands, e.g. the ones used on certain grids computing the pairing,
are genuine section measurements on the intended systems.
See Gauge and Anatomy.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Operand

open Emission Supply PIT DG
open scoped Ac

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I} {c : Seal.Mode}
variable {a : (f.bare U F m c).Scope}

/-- Representative of the wire on a positive width evaluation
(cf. MS4 `pairing`:313–321).
The right side uses the batch from evaluating the root at that packet.
Thus the *same batch* as in `Objective.wave` (at a staffed objective). -/
theorem wire_rep (g : StarFinder f U F m c) (q : a.Eye) (s : I) :
    (g.lens.wire q).rep s =
      f.t.contract (((f.years I).machine m).value ((f.bare U F m c).plate q.p).box s) :=
  rfl


omit [Db.Law] in
/-- Header check. Any width evaluation slot here (`Eye`) is at a
positive line: a parcel on the tester side, at positive width, with
limiting rank one. Positivity here means `Face.White` (even includes
some boundary widths). Only claiming this for bare objectives. -/
theorem line (q : a.Eye) :
    Parcel ((f.years I).machine m) (m.station U F)
      (f.years I).scenery.rolesTest q.p.val ∧
    F.White q.w ∧
    Filter.Tendsto (weight ((f.years I).machine m) q.p.val.box) U.f (nhds 1) := by
  refine ⟨q.p.ok.1, q.ok.live, ?_⟩
  rw [← q.rank]
  exact q.p.ok.1.tends

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Operand
