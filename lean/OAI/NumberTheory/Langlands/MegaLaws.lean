module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.InterpolationBasic
import OAI.NumberTheory.Langlands.ArithPortBasic
import OAI.NumberTheory.Langlands.PortLen
import OAI.NumberTheory.Langlands.Port.Laws
import OAI.NumberTheory.Langlands.AcBasic

/-! # Working with Mega realizations -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open ArithmeticIntersections Arith Packet

variable {R : Arith}

namespace Port
variable {A B : R.Bundle} (p : BPort A B)

theorem genTensor_cut (x : A.Cut) : R.genTensor.port p x = p.cut x := by
  obtain ⟨D,e,rfl⟩ := p.exists_bmk
  rw [cut_bmk, bmk, TensorPP.port_mk, Arith.genTensor_cyl]
  rfl

theorem arrayPP_cut (x : A.arrayPP.pred Mat.one) :
    p.arrayPP x = p.cut x :=
  (p.arrayPP_one x).trans (p.genTensor_cut x)

end Port
end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open scoped Ac
variable {R : Arith} {W : Wires R} {M : Mega W}

namespace Lifts

variable {u v : IsoA M.hub.inB M.hub.inB} {g g' : Sym}

theorem refl (M : Mega W) : M.Lifts 1 (.refl _) where
  app p := by rw [Port.ofIso_refl, Port.arrayPP_refl, one_smul]
  ports e := by rw [Port.ofIso_refl, Port.trans_refl, one_smul]

theorem trans (h : M.Lifts g u) (h' : M.Lifts g' v) : M.Lifts (g'*g) (u.trans v) where
  app p := by rw [Port.ofIso_trans, Port.arrayPP_trans, h.app, h'.app, mul_smul]
  ports e := by rw [Port.ofIso_trans, ← Port.trans_assoc, h.ports, h'.ports, mul_smul]

theorem inv (h : M.Lifts g u) : M.Lifts g⁻¹ u.symm where
  app p := by
    nth_rw 1 [← smul_inv_smul g p]
    rw [← h.app, ← Port.arrayPP_trans, ← Port.ofIso_trans, IsoA.self_trans_symm,
      Port.ofIso_refl, Port.arrayPP_refl]
  ports e := by
    nth_rw 1 [← smul_inv_smul g e]
    rw [← h.ports, Port.trans_assoc, ← Port.ofIso_trans, IsoA.self_trans_symm,
      Port.ofIso_refl, Port.trans_refl]

end Lifts

namespace Valid

variable (h : M.Valid) {a : Mat}
include h

theorem rank_obj (X : Word) : (W.obj X).rank = 1 := W.rank_obj h.rank_bundle X

theorem pos : 0 < M.hub.rank := by rw [h.rank]; exact zero_lt_one

theorem rep_le_rep {p q : M.space.pred a} : M.rep p ≤ M.rep q ↔ p ≤ q := by
  rw [← inf_eq_left, ← RawPP.Hom.app_inf, ← inf_eq_left (a := p)]
  constructor
  · intro e
    by_contra hn
    have hh := M.space.strict (lt_of_le_of_ne inf_le_left hn)
    rw [← h.len_rep, e, h.len_rep] at hh
    exact lt_irrefl _ hh
  · exact congrArg _

theorem rep_injective : Function.Injective (M.rep.app (X := a)) :=
  fun _ _ he => le_antisymm (h.rep_le_rep.mp he.le) (h.rep_le_rep.mp he.ge)

theorem len_put {X : Word} (e : X.Placement) (x : (W.obj X).arrayPP.pred a) :
    M.space.len (M.put e x) = (W.obj X).arrayRank x := by
  have hlen := ((M.land e).arrayLen_arrayPP h.pos (M.m.arrayPP (W.obj X) x)).trans
    (M.m.arrayLen_arrayPP _ x)
  rw [← h.rep_put] at hlen
  change M.hub.arrayRank (M.rep (M.put e x)) / M.hub.rank =
    (W.obj X).arrayRank x / (W.obj X).rank at hlen
  rwa [h.len_rep,h.rank,h.rank_obj,div_one,div_one] at hlen

theorem smul_put {X : Word} (g : Sym) (e : X.Placement) (x : (W.obj X).arrayPP.pred a) :
    g • (M.put e x) = M.put (g • e) x := by
  obtain ⟨u,hu⟩ := h.lifts g
  apply h.rep_injective
  rw [← hu.app, h.rep_put, h.rep_put, ← hu.ports, Port.arrayPP_trans]

theorem supports_put {X : Word} (e : X.Placement) (x : (W.obj X).arrayPP.pred a) :
    Supports e.range (M.put e x) := by
  intro g hg
  have hge : g • e = e := Word.Placement.ext fun i => hg _ ⟨i,rfl⟩
  rw [h.smul_put, hge]

set_option backward.isDefEq.respectTransparency.types false in
theorem put_port {X Y : Word} (f : X.Ar Y) (e : Y.Placement)
    (x : (W.obj X).arrayPP.pred a) :
    M.put e ((W.port f).arrayPP x) = M.put (e.pull f) x := by
  apply h.rep_injective
  rw [h.rep_put, h.rep_put, h.land_pull, Port.arrayPP_trans, M.m.arrayPP_port]

end Valid

@[expose] def putCut (M : Mega W) {X : Word} (e : X.Placement) :
    (W.obj X).Cut → M.space.pred Mat.one :=
  (M.put e).app (X := Mat.one)

@[expose] def repCut (M : Mega W) : M.space.pred Mat.one → M.hub.Cut :=
  M.rep.app (X := Mat.one)

section
variable (M : Mega W) {X : Word} (e : X.Placement)

@[simp] theorem putCut_top : M.putCut e ⊤ = ⊤ := (M.put e).app_top (X := Mat.one)

@[simp] theorem putCut_bot : M.putCut e ⊥ = ⊥ := (M.put e).app_bot (X := Mat.one)

theorem putCut_sup (p q : (W.obj X).Cut) :
    M.putCut e (p ⊔ q) = M.putCut e p ⊔ M.putCut e q :=
  (M.put e).app_sup (X := Mat.one) p q

theorem putCut_inf (p q : (W.obj X).Cut) :
    M.putCut e (p ⊓ q) = M.putCut e p ⊓ M.putCut e q :=
  (M.put e).app_inf (X := Mat.one) p q

theorem putCut_mono : Monotone (M.putCut e) :=
  fun _ _ h => inf_eq_left.mp (by rw [← putCut_inf, inf_eq_left.mpr h])

end

section
variable (M : Mega W)

@[simp] theorem repCut_top : M.repCut ⊤ = ⊤ := M.rep.app_top (X := Mat.one)

@[simp] theorem repCut_bot : M.repCut ⊥ = ⊥ := M.rep.app_bot (X := Mat.one)

theorem repCut_sup (p q : M.space.pred Mat.one) :
    M.repCut (p ⊔ q) = M.repCut p ⊔ M.repCut q :=
  M.rep.app_sup (X := Mat.one) p q

theorem repCut_inf (p q : M.space.pred Mat.one) :
    M.repCut (p ⊓ q) = M.repCut p ⊓ M.repCut q :=
  M.rep.app_inf (X := Mat.one) p q

theorem repCut_mono : Monotone M.repCut :=
  fun _ _ h => inf_eq_left.mp (by rw [← repCut_inf, inf_eq_left.mpr h])

end

namespace Valid
variable (h : M.Valid) {X : Word} (e : X.Placement)
include h

theorem repCut_le_repCut {x y : M.space.pred Mat.one} :
    M.repCut x ≤ M.repCut y ↔ x ≤ y := h.rep_le_rep

theorem repCut_injective : Function.Injective M.repCut := h.rep_injective

theorem rank_repCut (x : M.space.pred Mat.one) :
    M.S.rank (M.repCut x).obj = M.space.len x := h.len_rep x

theorem len_putCut (x : (W.obj X).Cut) :
    M.space.len (M.putCut e x) = R.rank x.obj := h.len_put (a := Mat.one) e x

theorem putCut_le_putCut {x y : (W.obj X).Cut} :
    M.putCut e x ≤ M.putCut e y ↔ x ≤ y := by
  refine ⟨?_, fun h => M.putCut_mono e h⟩
  rw [← inf_eq_left, ← putCut_inf, ← inf_eq_left (a := x)]
  intro he
  by_contra hn
  have hh := (W.obj X).arrayRank_strict (X := Mat.one)
    (show x ⊓ y < x from lt_of_le_of_ne inf_le_left hn)
  change R.rank (x ⊓ y).obj < R.rank x.obj at hh
  rw [← h.len_putCut e, he, h.len_putCut] at hh
  exact lt_irrefl _ hh

theorem putCut_injective : Function.Injective (M.putCut e) :=
  fun _ _ he => le_antisymm ((h.putCut_le_putCut e).mp he.le) ((h.putCut_le_putCut e).mp he.ge)

theorem repCut_putCut (x : (W.obj X).Cut) :
    M.repCut (M.putCut e x) = (M.land e).cut (M.m.g.sub x) := by
  refine (h.rep_put (a := Mat.one) e x).trans ?_
  erw [Port.arrayPP_cut, M.m.arrayPP_one]
  rfl

theorem smul_putCut (g : Sym) (x : (W.obj X).Cut) :
    g • M.putCut e x = M.putCut (g • e) x :=
  h.smul_put (a := Mat.one) g e x

theorem supports_putCut (x : (W.obj X).Cut) : Supports e.range (M.putCut e x) :=
  h.supports_put (a := Mat.one) e x

theorem putCut_port {Y : Word} (f : Y.Ar X) (y : (W.obj Y).Cut) :
    M.putCut e ((W.port f).cut y) = M.putCut (e.pull f) y :=
  (congrArg (M.putCut e) ((W.port f).arrayPP_cut y).symm).trans
    (h.put_port (a := Mat.one) f e y)

end Valid

namespace Realizes
variable {g : M.space.Gauge} (h : M.Realizes g)
include h

theorem height_repCut (x : M.space.pred Mat.one) :
    M.hub.height (M.repCut x) = g x := h.rep x

theorem gauge_putCut {X : Word} (e : X.Placement) (x : (W.obj X).Cut) :
    g (M.putCut e x) = (W.obj X).height x :=
  h.put (a := Mat.one) e x

end Realizes

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
