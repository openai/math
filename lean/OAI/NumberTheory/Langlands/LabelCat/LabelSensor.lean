module

public import OAI.NumberTheory.Langlands.LabelRows
public import OAI.NumberTheory.Langlands.LabelCat.LabelIncl
public import OAI.NumberTheory.Langlands.SGFun.ToRows
public import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Sensor functor
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LabelCat

open CategoryTheory.Langlands

open scoped Ac SG

variable {C : Ac} [Tensor C] [Rows C] {G : SG} (L : LabelCat C G) [L.Law]

@[instance_reducible]
def sensorRow (s : G) := L.rMk 1 s

def sensorMap {s t : G} (g : GA s t) : Row.Iso (L.sensorRow s) (L.sensorRow t) :=
  Row.lIso _ _ g (.refl 1)

def sensorMul (s t : G) :
    Row.Iso (L.sensorRow s * L.sensorRow t) (L.sensorRow (s ⋄₉ t)) :=
  Row.lIso _ _ (.id (s ⋄₉ t)) (.mulOne 1)

def sensorUnit : Row.Iso 1 (L.sensorRow G.one) :=
  Row.lIso _ _ (.id G.one) (.refl 1)

theorem sensorMap_hom {s t : G} (g : GA s t) :
    (L.sensorMap g).hom =
      L.single (L.pure_atom (tUnit C) s) (L.pure_atom (tUnit C) t) g (aid (tUnit C)) := rfl

theorem sensorMul_hom (s t : G) :
    (L.sensorMul s t).hom =
      L.single ((L.pure_atom (tUnit C) s).mul (L.pure_atom (tUnit C) t))
        (L.pure_atom (tUnit C) (s ⋄₉ t)) (.id (s ⋄₉ t)) (tRUnit (tUnit C)).hom := rfl

theorem sensorUnit_hom :
    L.sensorUnit.hom =
      L.single L.pure_unit (L.pure_atom (tUnit C) G.one) (.id G.one) (aid (tUnit C)) := rfl

theorem sensorRow_obj (s : G) : (L.sensorRow s).obj = L.atom (tUnit C) s := rfl

-- Normalize row wrappers and constraints first; then split
-- labelled identities into separate equations in G and C.
local macro "cross" : tactic => `(tactic|
  (simp only [sensorMap_hom, sensorMul_hom, sensorUnit_hom]
   try dsimp only [Row.obj_mul, Row.obj_one, sensorRow_obj]))

local macro "parts" : tactic => `(tactic|
  (simp only [single_tensor, single_seq]
   apply single_congr <;>
     (try dsimp only [base_atom, lab_atom, base_tensor, lab_tensor, base_unit, lab_unit]) <;>
     simp only [GA.id_seq, GA.seq_id, GA.tensor_id, tMap_aid, Mor.aid_seq, Mor.seq_aid]))

/-- Label inclusion on unit row. -/
@[instance_reducible]
def sensor : SGFun G (Row.core L.cat) := by
  refine SGFun.toRows L.sensorRow L.sensorMap L.sensorMul L.sensorUnit
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    exact (L.aid_eq (L.pure_atom (tUnit C) s)).symm
  · intro _ _ _ _ _
    cross
    parts
  · intro _ _ _ _ _ _
    cross
    parts
  · intro s t r
    cross
    rw [L.aid_eq (L.pure_atom _ r), L.aid_eq (L.pure_atom _ s),
      L.assoc_eq (L.pure_atom _ s) (L.pure_atom _ t) (L.pure_atom _ r)]
    parts
    have h := tTriangle (tUnit C) (tUnit C)
    rw [tLUnit_tUnit] at h
    rw [raₐ% h]
  · intro s t
    cross
    rw [L.braid_eq (L.pure_atom _ s) (L.pure_atom _ t)]
    parts
    rw [tBraid_tRUnit, tLUnit_tUnit]
  · intro s
    cross
    rw [L.aid_eq (L.pure_atom _ s), L.lunit_eq (L.pure_atom _ s)]
    parts
    rw [tLUnit_tUnit]
  · intro s
    cross
    rw [L.aid_eq (L.pure_atom _ s), L.runit_eq (L.pure_atom _ s)]
    parts

theorem sensor_row (s : G) : L.sensor.row s = L.sensorRow s := rfl

theorem sensor_iso {s t : G} (g : GA s t) : L.sensor.iso g = L.sensorMap g := rfl

theorem sensor_mulIso (s t : G) : L.sensor.mulIso s t = L.sensorMul s t := rfl

theorem sensor_unitIso : L.sensor.unitIso = L.sensorUnit := rfl

end OAI.NumberTheory.Langlands.LabelCat
