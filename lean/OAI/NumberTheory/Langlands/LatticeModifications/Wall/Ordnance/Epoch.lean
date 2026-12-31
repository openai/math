module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Volume
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Body
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arriving
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLedger

/-!
# Calibrated stock
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
open AG Shape
variable {R : Roster} {S : Shape R}

structure Epoch (A : Ordnance S) where
  armed : A.Armed
  body : A.Body
  ledger : A.bunker.Ledger
  paid : ledger.Paid
  gross (X : A.Rig) (w) : (ledger.crop X).gross (X.farm.hrz w) = S.volume w
  cal {F : FieldOver R.toGround} {C : Scene S F} {t} :
    A.Active C t → ∀ X : A.Rig, X.M.Calibrated X.r t C
  unique {F : FieldOver R.toGround} {t : unitBall F.K} :
    0 < -Real.log ‖t‖ → ∀ (X : A.Rig) p d, ∃! x, X.M.Arrived X.r t p d x


variable {A : Ordnance S}

lemma Armed.partialWidth (h : A.Armed) (X : A.Rig) {w} (hw : S.PartialWidth w) :
    X.farm.hrz w ∈ X.farm.special.gd.weak :=
  fun b => hw.nonneg (b.eval.comp X.farm.hrz) (fun _ hv => h.width X hv b)


lemma Body.partialWidth (h : A.Body) {O} (X : A.Cell O) {w} (hw : S.PartialWidth w) :
    X.farm.hrz w ∈ X.farm.special.gd.weak :=
  fun b => hw.nonneg (b.eval.comp X.farm.hrz) (fun _ hv => h.width X hv b)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
