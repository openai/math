module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.SubStage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedSeq
public import OAI.NumberTheory.Langlands.ResolutionLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedRecognition

/-! Horizontal inclusion across restricted wire systems. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WireClass

open ArithmeticIntersections Arith

variable {R : Arith} {W W' : WireClass R}

/-- Wire class inclusion. -/
def Within (W W' : WireClass R) : Prop := ∀ A, W.OK A → W'.OK A

namespace Within

variable (h : W.Within W')

@[implicit_reducible] def onN : AF W.N W'.N :=
  W'.fullSub.lift W.incl.toAF (fun X => h _ X.property)

/-- Base restriction (defeq on tensor constraints). -/
@[implicit_reducible] def pull {C : Ac} [Tensor C] (F : TFun W'.N C) : TFun W.N C where
  toAF := h.onN.seq F.toAF
  mul X Y := F.mul (h.onN X) (h.onN Y)
  mul_nat f g := F.mul_nat (h.onN.map f) (h.onN.map g)
  assoc X Y Z := F.assoc (h.onN X) (h.onN Y) (h.onN Z)
  braid X Y := F.braid (h.onN X) (h.onN Y)
  unit := F.unit
  lunit X := F.lunit (h.onN X)
  runit X := F.runit (h.onN X)

@[implicit_reducible] def pullT {S S' : Arith} {F : TFun W'.N S.B} {F' : TFun W'.N S'.B}
    (m : BasedTMap F F') : BasedTMap (h.pull F) (h.pull F') where
  toTMap := m.toTMap
  iso := m.iso.pre h.onN
  iso_mul X Y := m.iso_mul (h.onN X) (h.onN Y)
  iso_unit := m.iso_unit

end Within

variable [R.NeutralTensor] {U V : R.wires.Sub}

variable (W U)
theorem within_all : W.Within all := fun _ => W.neutral

theorem valid_horiz [ResolutionAPI false] : (W.horiz U false).Valid false :=
  ResolutionAPI.valid (W.arithModel U) (by simp)

variable {W U}

theorem iso_of_cut [ResolutionAPI false] [BasedUniqueAPI] {S : Arith} {F : TFun W.N S.B}
    (i j : BasedTMap (W.horiz U false).F F)
    (e : ∀ ⦃X⦄ (p : (W.restrict U).sys.pred X),
      i.cut ((W.horiz U false).cut p) = j.cut ((W.horiz U false).cut p)) :
    Nonempty (i.Iso j) := by
  have h := W.valid_horiz U
  refine (i.nonempty_iso_iff j h.generates (by simp) (by simp)).mpr ?_
  intro X x
  obtain ⟨p,rfl⟩ := h.full x
  exact e p

namespace Within

variable (h : W.Within W') (V)

/-- Reindex a thin predicate in the larger class. -/
def widen {X} (p : (W.restrict V).sys.pred X) :
    (W'.restrict V).sys.pred (h.onN X) := ⟨p.val,p.property⟩

local notation "J" => W'.horiz V false

def back : (W.restrict V).sys.ArithModel where
  R := (J).R
  F := h.pull (J).F
  emb := {
    app p := (J).emb (h.widen V p)
    app_top {X} := (J).emb.app_top (X := h.onN X)
    app_bot {X} := (J).emb.app_bot (X := h.onN X)
    app_sup p q := (J).emb.app_sup (h.widen V p) (h.widen V q)
    app_inf p q := (J).emb.app_inf (h.widen V p) (h.widen V q)
    app_map f p := (J).emb.app_map (h.onN.map f) (h.widen V p)
    app_pre f p := (J).emb.app_pre (h.onN.map f) (h.widen V p)
    app_cyl Y _ p := (J).emb.app_cyl (h.onN Y) (h.widen V p)
    rk_app p := (J).emb.rk_app (h.widen V p)
  }

variable {V}

local notation "H" => W.horiz U false

def up (l : U ≤ V) {X} (p : (W.restrict U).sys.pred X) :
    (W'.restrict V).sys.pred (h.onN X) := ⟨p.val, l p.property⟩

/-- Commuting lift of the inclusion. -/
def Includes (l : U ≤ V) (i : BasedMap (H).F (h.pull (J).F)) : Prop :=
  ∀ ⦃X⦄ (p : (W.restrict U).sys.pred X),
    i.cut ((H).cut p) = (J).cut (h.up l p)

variable [ResolutionAPI false]

theorem inclusion [BasedLiftAPI false] (l : U ≤ V) : ∃ i, h.Includes l i := by
  have a := W.valid_horiz U
  have b := W'.valid_horiz V
  let j := W.restrictEmb (WireSys.Sub.inclusion l)
  obtain ⟨i,k⟩ := a.full.exists_lift_map a.generates (h.back V) (by simp) j (fun {_} p _ =>
    (b.d_eq (h.up l p)).trans (a.d_eq p).symm)
  exact ⟨i,k⟩

variable {h} {l : U ≤ V} {i : BasedMap (W.horiz U false).F (h.pull (W'.horiz V false).F)}

theorem Includes.commutes [BasedUniqueAPI] (k : h.Includes l i) :
    Nonempty ((i.toBasedTMap.seq (h.pullT (J).realize.toBasedTMap)).Iso
      (H).realize.toBasedTMap) := by
  apply iso_of_cut
  intro X p
  rw [BasedTMap.seq_toBasedAddMap, BasedAddMap.seq_cut, k p]
  exact ((W'.valid_horiz V).realize_cut (h.up l p)).trans
    ((W.valid_horiz U).realize_cut p).symm

end Within
end OAI.NumberTheory.Langlands.FundamentalCurve.WireClass
