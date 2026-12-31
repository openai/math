module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Detect
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Family

/-!
# Trajectory Laws

Assembly API. Calibration, box and marking agreements, periods,
height, separation by detector/slit geometry.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]

/-- Core trajectory theorems. -/
class HaveTrajectory : Prop extends HaveKinematics where
  fieldLaws {F : Type} [Field F] [NumberField F] (S : FieldSetup F) :
    S.OkLie ∧ S.RoofLaws ∧
      ∀ {p : Nat.Primes} (l : S.Scope p), l.HeightLaws ∧ l.Detection ∧ l.FamilyLaw

namespace FieldSetup

variable [HaveTrajectory] (S : FieldSetup F)

lemma okLie : S.OkLie := (HaveTrajectory.fieldLaws _).1

lemma roofs : S.RoofLaws := (HaveTrajectory.fieldLaws _).2.1

namespace Scope
variable {S} {p : Nat.Primes} (l : S.Scope p)

lemma heights : l.HeightLaws := ((HaveTrajectory.fieldLaws _).2.2 l).1

lemma detection : l.Detection := ((HaveTrajectory.fieldLaws _).2.2 l).2.1

lemma familyLaw : l.FamilyLaw := ((HaveTrajectory.fieldLaws _).2.2 l).2.2

end Scope
end FieldSetup
end OAI.NumberTheory.Langlands.LatticeModifications
