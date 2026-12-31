module

public import OAI.NumberTheory.Langlands.Wires.Running.RunPP
public import OAI.NumberTheory.Langlands.Porthole.Core
public import OAI.NumberTheory.Langlands.TensorPP.Controller
import OAI.NumberTheory.Langlands.Quiet
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Viewing through windows

Each positive width of a rich running system is a porthole, equipped with
storage on cuts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
universe u v

namespace Wires

theorem MatMap.Extension.sub_graph
    {N C : Ac.{u}} [Abel C] [Depths C] [Measured C]
    {M D : Ac.{v}} [Abel D] [Depths D] [Measured D]
    {W : Wires N C} {V : Wires M D} {F : AF N M} {f : W.MatMap V F}
    (K : f.Extension) {d} {X Y} (a : Mor (W.eval d X) (W.eval d Y)) :
    K.sub ((W.eval d).graphSb a) = (F.seq (V.eval d)).graphSb (K.arr a) := by
  rw [AF.graphSb_eq_range, AF.graphSb_eq_range, K.sub_range,
    K.arr_add, K.arr_seq, K.arr_eval, K.arr_eval]
  rfl

namespace Running

variable {N C : Ac.{u}} [Tensor N] [Abel C] [Depths C] [Measured C]
variable [ExtensionKit.{u,u}] {W : Wires N C} [W.Rich]
variable {S : Store} (R : W.Running S) {X Y : N} {d : ℝ}

theorem tpp_wr (a : Mor (W.eval d X) (W.eval d Y)) (Z : N) :
    (R.tpp d).active.wr a Z = (R.activeAt d).wr a Z := by
  apply (((tRight Z).seq (W.eval d)).graphSb_inj (X := X) (Y := Y)).mp
  rw [← TensorPP.cyl_graph, ← R.whiskEx_arr]
  exact (R.whiskEx Z).sub_graph a

theorem tpp_wl (Z : N) (a : Mor (W.eval d X) (W.eval d Y)) :
    (R.tpp d).active.wl Z a = (R.activeAt d).wl Z a := by
  rw [Active.wl, Active.wl, tpp_wr]

theorem movePP_map (m) (a : Mor (W.eval d X) (W.eval d Y)) :
    (R.movePP d m).mapWire a = (R.storedAt d).move m a := by
  apply (W.eval d).graphSb_inj.mp
  rw [← RawPP.Hom.wireSb_graph, ← R.moveEx_arr]
  exact (R.moveEx m).sub_graph a

/-- Control at each width. -/
def controller (d : ℝ) : (R.tpp d).Controller S where
  run := R.movePP d
  one := R.moveSb_one
  mul m n := R.moveSb_mul m n
  compat := R.movePP_compat d
  tiny := (R.storageSb d _).exists_tiny'
  disjoint hd _ _ _ p g := by
    rw [tpp_wl, movePP_map]
    exact R.cyl_disjoint ((R.storageSb d _).supports_move _ p)
      ((R.storedAt d).supports_move _ g) hd
  inner ht _ hm := by
    obtain ⟨u, hu, h⟩ := (R.storedAt d).inner ht hm
    refine ⟨u, fun hj => ?_, fun p => ?_⟩
    · rw [movePP_map, movePP_map, hu hj]
    · rw [tpp_wl]
      obtain ⟨Y, a, rfl⟩ := W.X_range_surj p
      change Mor.push _ (R.cyl _ _) = R.cyl _ (R.moveSb _ _)
      rw [moveSb_range, cyl_range, cyl_range, ← Mor.range_seq, h]
      exact ((R.activeAt d).wlIso Y u).hom_epic.range_seq _

theorem controller_move (m) (a : Mor (W.eval d X) (W.eval d Y)) :
    (R.controller d).stored.move m a = (R.storedAt d).move m a :=
  R.movePP_map m a

/-- Positive width as a porthole. -/
def port (hd : 0 < d) : Porthole (W.eval d) where
  ten := R.tpp d
  W := d
  pos := hd
  unit := by rw [W.len_eval, max_eq_left hd.le, R.rank_unit, mul_one]
  sz p Y := by
    rw [W.len_eval, max_eq_left hd.le, mul_div_cancel_left₀ _ hd.ne']
    exact R.sb_cyl Y p

theorem port_rank (hd : 0 < d) (X : N) :
    (R.port hd).rank X = W.rank X := by
  unfold Porthole.rank
  rw [W.len_eval, max_eq_left hd.le]
  exact mul_div_cancel_left₀ _ hd.ne'

end Running
end Wires
end OAI.NumberTheory.Langlands
