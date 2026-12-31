module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Heat

/-!
# Pull above a heater
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Heat

open AG _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {A : Ordnance S} {h : A.Heat}
  {O P : Layer S} {X : A.Cell O} {Y : A.Cell P}

namespace On

variable (hx : h.On X)

def map : X.M.Map h.M := hx.2.choose

lemma unit : hx.map.layer.e = 1 := hx.2.choose_spec.1
lemma equivariant : X.M.act.Equivariant h.M.act hx.map.map := hx.2.choose_spec.2

include hx in
lemma pos : (1:ℕ∞) ≤ O.level := hx.map.layer.le

def farmMap : X.farm.Map h.M.farm :=
  hx.map.farmMap hx.equivariant


lemma map_uniq (b : A.Body) (hv : h.Valid) (a : X.M.Map h.M) (ha : a.layer.e = 1) :
    a = hx.map :=
  b.uniq_rise h.M hv.polarized (Layer.Map.eq_plain (ha.trans hx.unit.symm))

lemma trans (b : A.Body) (hv : h.Valid) (a : X.Arrow Y) :
    (hx.next a).map = a.map.trans hx.map :=
  ((hx.next a).map_uniq b hv _
    (by change a.layer.e * _ = 1; rw [a.unit,one_mul]; exact hx.unit)).symm


lemma trans_farmMap (b : A.Body) (hv : h.Valid) (a : X.Arrow Y) :
    (hx.next a).farmMap = a.farmMap.trans hx.farmMap := by
  simp only [farmMap, hx.trans b hv a, Cell.Arrow.farmMap]
  exact Model.Map.farmMap_trans _ _ _ _

abbrev fee := hx.farmMap.transplant.fee
abbrev pull := EPicR.pull hx.farmMap.transplant.map


lemma scalar : hx.fee (VDivR.scalar _) = VDivR.scalar _ := by
  rw [fee,Farm.Map.fee_scalar,show hx.farmMap.layer.e = 1 from hx.unit]
  exact one_smul ℕ _

lemma hrz (w) : hx.pull (h.M.farm.hrz w) = X.farm.hrz w :=
  hx.farmMap.pull_hrz le_rfl w

lemma cl (d) : X.farm.cl (hx.fee d) = hx.pull (h.M.farm.cl d) := by
  change EPicR.pull _ (VDivR.cls (VDivR.pull _ _ d)) =
    EPicR.pull hx.farmMap.special.gdMap (EPicR.pull _ _)
  rw [VDivR.cls_pull, ← EPicR.pull_comp, ← EPicR.pull_comp]
  exact DFunLike.congr_fun (pull_eq_of_arr hx.farmMap.comm.symm hx.farmMap.comm_arr.symm) _

lemma trans_fee (b : A.Body) (hv : h.Valid) (a : X.Arrow Y) (d) :
    (hx.next a).fee d = a.transplant.fee (hx.fee d) := by
  rw [fee, hx.trans_farmMap b hv,Farm.Map.transplant_trans]; rfl

end On
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Heat
