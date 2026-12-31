module

public import OAI.NumberTheory.Langlands.WireSys.Sub.Horizontal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass

/-!
# A horizontal stage

Common API for slots and jet functors, also used by spectra.
By default all wires (ambient neutrals).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith

namespace FundamentalCurve

/-- Realization over an ambient arithmetic. -/
structure HStage (R : Arith) [R.NeutralTensor] (W : WireClass R := .all) where
  H : Arith
  F : TFun W.N H.B
  realize : BasedMap F W.incl

namespace HStage

variable {R : Arith} [R.NeutralTensor] {W : WireClass R} (S : HStage R W)

/-- Validity for most applications. -/
structure Valid (close : Bool := false) : Prop where
  generates : S.F.FormGenerates close
  cutExact : S.realize.CutExact
  coherent : S.H.Coherent
  complete : close = true → S.H.FormComplete

/-- This cut descends through the realization. -/
def HasCut {X : W.N} (p : (W.ofN X).Cut) : Prop :=
  ∃ q : (S.F.bundle X).Cut, S.realize.cut q = p

/-- Descend a cut when possible. -/
@[no_expose] def descend {X : W.N} (p : (W.ofN X).Cut) : (S.F.bundle X).Cut :=
  open Classical in if h : S.HasCut p then h.choose else ⊥

theorem HasCut.descend {S : HStage R W} {X : W.N} {p : (W.ofN X).Cut}
    (h : S.HasCut p) : S.realize.cut (S.descend p) = p := by
  rw [HStage.descend, dite_eq_left h]
  exact h.choose_spec

end HStage
end FundamentalCurve

namespace WireSys.Sub

variable {R : Arith} [R.NeutralTensor]

/-- Horizontal resolution as a stage. -/
@[instance_reducible] def stage (U : R.wires.Sub) (close : Bool) : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.HStage R where
  H := (U.horiz close).R
  F := (U.horiz close).F
  realize := (U.horiz close).realize

variable {U : R.wires.Sub} {close : Bool}

theorem stage_valid (h : (U.horiz close).Valid close)
    (hH : (U.horiz close).R.Coherent) :
    (U.stage close).Valid close :=
  ⟨h.generates, h.cutExact, hH, h.complete⟩

theorem stage_hasCut_iff (h : (U.horiz close).Valid close) {X : R.N} {p : R.wires.pred X} :
    (U.stage close).HasCut (X := X) p ↔ U.mem p := by
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨q,rfl⟩ := h.full q
    change U.mem ((U.horiz close).realize.cut _)
    rw [h.realize_cut]
    exact q.property
  · exact fun hp => ⟨_, h.realize_cut ⟨p,hp⟩⟩

end WireSys.Sub

end OAI.NumberTheory.Langlands
