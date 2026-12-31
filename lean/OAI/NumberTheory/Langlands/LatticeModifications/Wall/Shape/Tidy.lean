module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Traffic
public import OAI.NumberTheory.Langlands.AG.GD.Permit
public import OAI.NumberTheory.Langlands.LatticeModifications.BranchPerfect

/-!
# Perfect locality on trim traffic
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ∞} {A : R.Alg}

/-- Locality input for the harmless constant auxiliary factor.
Follows from projective space being a scheme. -/
class Tidy : Prop where
  perfect : PerfectLocal R.p S.auxiliary
  zar : Zariski S.auxiliary

attribute [local instance] Tidy.perfect Tidy.zar

instance [S.Tidy] : PerfectLocal R.p (S.uTrim m) := by
  unfold uTrim hall
  infer_instance

instance [S.Tidy] : Zariski (S.uTrim m) := by
  unfold uTrim hall
  infer_instance

instance : PerfectLocal R.p (R.taxi m).arr :=
  inferInstanceAs (PerfectLocal R.p (pi (fun _ : R.I => isoJet R.p R.k R.n R.E m)))

instance : Zariski (R.taxi m).arr :=
  inferInstanceAs (Zariski (pi (fun _ : R.I => isoJet R.p R.k R.n R.E m)))

instance [S.Tidy] : Zariski (S.traffic m).arr :=
  inferInstanceAs (Zariski (pb (R.taxi (S.throttle m)).src (S.foot m)))

instance [S.Tidy] : PerfectLocal R.p (S.trim m) := by
  have : PerfectLocal R.p (pt R.k) :=
    inferInstanceAs (PerfectLocal R.p ((pt R.k).onCore R.p))
  exact perfectLocal_pb ..

instance [S.Tidy] : Zariski (S.street m).arr :=
  .of_isPullback (GD.restrict_boundary_square ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
