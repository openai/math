module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Cell
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ActionLaws

/-!
# Tensor product and gate action on cells

The two operations are

* parallel product via small representative product
* gate action via literal matrix push.

These are characterized by `Cell.pack_val` and `Cell.run_val`.

Implementation detail: `vac` and `basePt` are definitionally `cellO`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Filter Circuit ShiftedLattice

variable {ι : Type} {W : Env ι} {A B : ThermalReg W.thermalScale}

section
variable {w : ThermalScale ι}

lemma MatrixIso.bulk_eq {X Y : ThermalReg w} (g : X ⇝ Y) : X.bulk = Y.bulk := by
  ext i
  exact congrArg (fun n : ℕ => (n:ℝ)) (g.card_eq i)

lemma MatrixIso.surj {X Y : ThermalReg w} (g : X ⇝ Y) (i) : Surj (g.mat i) :=
  Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨g.back i, g.forward i⟩
end

section
variable [Sound]

/-- Floor formula specifying gate action. -/
def MatrixIso.act (g : A ⇝ B) (x : Floor W A) : Floor W B :=
  (x.rescale (Pace.fits_of_eq g.bulk_eq)).push _ g.mat g.surj

structure CellActionLaws (W : Env ι) [Wires (Cell W)] : Prop where
  market : LatticeAction (Cell W)
  vacuum : vac = cellO W unitR
  base_pair (A B : ThermalReg W.thermalScale) : cellO W (A ◇ B) = cellO W A ⊠ cellO W B
  balanced {A B : ThermalReg W.thermalScale} (g : A ⇝ B) :
    Balanced (cellO W B) (run g (cellO W A))
  span : MatrixIso.SpanLaw (Cell W)
  origin : MatrixIso.OriginLaw (Cell W) (cellO W)
  run_val {A B : ThermalReg W.thermalScale} (g : A ⇝ B) (x : Cell W A) :
    (run g x).val = g.act x.val
  pack_val {A B : ThermalReg W.thermalScale} (x : Cell W A) (y : Cell W B)
    {p : Rep W A.bulk A.toFrame} {q : Rep W B.bulk B.toFrame}
    (hp : p.Small) (hq : q.Small) (ex : x.val = p.lat) (ey : y.val = q.lat) :
    (x ⊠ y).val = (p.prod q).lat.rescale (Pace.fits_of_eq (Reg.bulk_prod _ _).symm)
end

/-- Assembly proposition. -/
class HasCellAction : Prop where
  exists_wired {ι : Type} (W : Env ι) [Sound] : ∃ _ : Wires (Cell W), CellActionLaws W

namespace HasCellAction

section
variable {R : Type*} [GateSystem R] {X : R → Type*}

@[implicit_reducible] def changeVac (w : Wires X) (e : X unitR) (h : vac = e) : Wires X :=
  { w with
    vac := e
    run_left := by subst e; exact run_left
    run_right := by subst e; exact run_right }

lemma changeVac_eq (w : Wires X) (e) (h) : changeVac w e h = w := by
  subst e; rfl
end

variable (W) [Sound] [HasCellAction]

instance wires : Wires (Cell W) :=
  letI w := (exists_wired W).choose
  changeVac w (cellO W unitR) (exists_wired W).choose_spec.vacuum

lemma wired : CellActionLaws W := by
  rw [wires, changeVac_eq]
  exact (exists_wired W).choose_spec

instance : LatticeAction (Cell W) := (wired W).market
instance : IsometricGates (Cell W) := LatticeAction.rig

instance : Anchor (Cell W) where
  basePt := cellO W
  base_unit := rfl
  base_pair := (wired W).base_pair
  run_balanced := (wired W).balanced

instance : MatrixIso.Gallery (Cell W) where
  span := (wired W).span
  origin := (wired W).origin
end HasCellAction

namespace Cell

variable [Sound] [HasCellAction]

lemma base_eq (A : ThermalReg W.thermalScale) : basePt A = cellO W A := rfl
lemma vac_eq (W : Env ι) : vac = cellO W unitR := rfl

lemma run_val (g : A ⇝ B) (x : Cell W A) :
    (run g x).val = g.act x.val :=
  (HasCellAction.wired W).run_val g x

lemma pack_val (x : Cell W A) (y : Cell W B)
    {p : Rep W A.bulk A.toFrame} {q : Rep W B.bulk B.toFrame}
    (hp : p.Small) (hq : q.Small) (ex : x.val = p.lat) (ey : y.val = q.lat) :
    (x ⊠ y).val = (p.prod q).lat.rescale (Pace.fits_of_eq (Reg.bulk_prod _ _).symm) :=
  (HasCellAction.wired W).pack_val x y hp hq ex ey
