module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel.CagePre
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel.Move
public import OAI.NumberTheory.Langlands.WireSys.ArithModel.ModelTensor

/-!
# Panel operations in an arithmetic model
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel

open Combinatorics.Langlands ArithmeticIntersections

open scoped Ac
open Arith.Bundle
open Panel

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}
  (M : S.ArithModel) {X Y : C}

abbrev Pan (X : C) := (M.bundle X).Panel

def panIso (e : IsoA X Y) : M.Pan X ≃o M.Pan Y :=
  move (M.isoObj e)

theorem continuous_panIso (e : IsoA X Y) : Continuous (M.panIso e) :=
  continuous_move _

@[simp] theorem colen_panIso (e : IsoA X Y) (x : M.Pan X) :
    (M.panIso e x).colen = x.colen := colen_move ..

@[simp] theorem panIso_symm (e : IsoA X Y) : M.panIso e.symm = (M.panIso e).symm := rfl

theorem panIso_panel (e : IsoA X Y) (c : M.R.Curtain) :
    M.panIso e (c.panel _) = c.panel _ := move_curtain ..

def tenPan (x : M.Pan X) (y : M.Pan Y) : M.Pan (X ⊗ₒ Y) :=
  move (M.mulObj X Y) (x.tensor y)

theorem mass_bundle (X : C) : S.mass X = (M.bundle X).rank := by
  rw [M.emb.mass_eq, Arith.wireOver, TFun.wireSys, mass_pull, mass_ofCategory]
  rfl

theorem tenPan_left (x : M.Pan X) (Y : C) :
    ScalesGap (S.mass X) (M.tenPan (Y := Y) x) := by
  constructor
  intro y z
  rw [tenPan, tenPan, gap_move, M.mass_bundle, (scalesGap_tensor_left x).map_gap]

theorem tenPan_right (X : C) (y : M.Pan Y) :
    ScalesGap (S.mass Y) (fun x : M.Pan X => M.tenPan x y) := by
  constructor
  intro x z
  rw [tenPan, tenPan, gap_move, M.mass_bundle]
  exact (scalesGap_tensor_right y).map_gap x z

@[simp] theorem tenPan_top : M.tenPan (⊤ : M.Pan X) (⊤ : M.Pan Y) = ⊤ := by
  simp [tenPan]

theorem colen_tenPan (x : M.Pan X) (y : M.Pan Y) :
    (M.tenPan x y).colen = S.mass X * y.colen + x.colen * S.mass Y := by
  rw [tenPan, colen_move, colen_tensor, M.mass_bundle, M.mass_bundle]

theorem tenPan_mono {x x' : M.Pan X} {y y' : M.Pan Y} (hx : x ≤ x') (hy : y ≤ y') :
    M.tenPan x y ≤ M.tenPan x' y' :=
  (move _).monotone (tensor_mono hx hy)

theorem tenPan_panel_top (X Y : C) (c : M.R.Curtain) :
    M.tenPan (X := X) (Y := Y) (c.panel _) ⊤ = c.panel _ := by
  rw [tenPan, c.panel_tensor_top, move_curtain]

theorem tenPan_top_panel (X Y : C) (c : M.R.Curtain) :
    M.tenPan (X := X) (Y := Y) ⊤ (c.panel _) = c.panel _ := by
  rw [tenPan, c.top_tensor_panel, move_curtain]

theorem tenPan_bound {x : M.Pan X} {y : M.Pan Y} (hx : x.Bound) (hy : y.Bound) :
    (M.tenPan x y).Bound :=
  (hx.tensor hy).move _

variable [M.R.IsDense] [M.R.FormComplete]

theorem panIso_widen (e : IsoA X Y) {x : M.Pan X} (hx : x.Bound) (p : S.pred X) :
    M.panIso e (x.widen (M.cut p)) = (M.panIso e x).widen (M.cut (S.map e.hom p)) := by
  rw [cut_map]
  exact move_widen (M.isoObj e) hx _

theorem widen_cyl {x : M.Pan X} (hx : x.Bound) (p : S.pred X) (Y : C) :
    (M.tenPan x ⊤).widen (M.cut (S.ten.cyl Y p)) = M.tenPan (x.widen (M.cut p)) ⊤ := by
  rw [cut_cyl, tenPan, mulGen, mapIso_hom, ← move_widen _ (hx.tensor bound_top),
    hx.widen_tensor_top, tenPan]

theorem widen_lcyl (X : C) {y : M.Pan Y} (hy : y.Bound) (p : S.pred Y) :
    (M.tenPan ⊤ y).widen (M.cut (S.ten.lcyl X p)) = M.tenPan ⊤ (y.widen (M.cut p)) := by
  rw [cut_lcyl, tenPan, mulGen, mapIso_hom, ← move_widen _ (bound_top.tensor hy),
    hy.widen_top_tensor, tenPan]

/-- Cage in model coordinates. -/
def cagePan (p : S.pred X) (y : M.Pan Y) : M.Pan (X ⊗ₒ Y) :=
  move (M.mulObj X Y) (y.cage (M.cut p))

theorem cagePan_eq {c : M.R.Curtain} {y : M.Pan Y} (h : c.panel _ ≤ y) (p : S.pred X) :
    M.cagePan p y =
      M.tenPan ((c.panel _).widen (M.cut p)) ⊤ ⊔ M.tenPan ⊤ y := by
  rw [cagePan, cage_eq h, map_sup, tenPan, tenPan]

variable {y z : M.Pan Y} (hy : y.Bound)
include hy

theorem cagePan_widen (p : S.pred X) :
    M.cagePan p y = (M.tenPan ⊤ y).widen (M.cut (S.ten.cyl Y p)) := by
  rw [cut_cyl, mulGen, mapIso_hom, tenPan, ← move_widen _ (bound_top.tensor hy), cagePan,
    cage]

theorem cagePan_bound (p : S.pred X) : (M.cagePan p y).Bound :=
  (hy.cage _).move _

theorem cagePan_mono (h : y ≤ z) (p : S.pred X) : M.cagePan p y ≤ M.cagePan p z :=
  (move _).monotone (hy.cage_mono h _)

theorem colen_cagePan (p : S.pred X) :
    (M.cagePan p y).colen = (S.mass X - rk p) * y.colen := by
  rw [cagePan, colen_move, hy.colen_cage, M.mass_bundle,
    show rk (M.cut p) = rk p from M.emb.rk_app p]

variable (hz : z.Bound)
include hz

theorem cagePan_sup (p : S.pred X) : M.cagePan p (y ⊔ z) = M.cagePan p y ⊔ M.cagePan p z := by
  rw [cagePan, hy.sup_cage hz, map_sup, cagePan, cagePan]

theorem cagePan_inf (p : S.pred X) : M.cagePan p (y ⊓ z) = M.cagePan p y ⊓ M.cagePan p z := by
  rw [cagePan, hy.inf_cage hz, map_inf, cagePan, cagePan]

theorem gap_cagePan (p : S.pred X) :
    gap (M.cagePan p y) (M.cagePan p z) = (S.mass X - rk p) * gap y z := by
  rw [cagePan, cagePan, gap_move, hy.gap_cage hz, M.mass_bundle,
    show rk (M.cut p) = rk p from M.emb.rk_app p]

end OAI.NumberTheory.Langlands.WireSys.ArithModel
