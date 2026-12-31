module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
public import OAI.NumberTheory.Langlands.TFun.EquivBack
public import OAI.NumberTheory.Langlands.BipSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.CutForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Over
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.MapInverse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSlice
public import OAI.NumberTheory.Langlands.EquivExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionFormBounds

/-!
# Transport arithmetic along an equivalence of generic categories
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Arith
open scoped Ac

structure Retarget (L : Arith) (g : Gen) where
  F : TFun L.G g.G
  equiv : F.IsEquiv
  rank (X) : g.rank (F X) = L.rank X

variable {L : Arith} {g : Gen}
namespace Retarget
variable (t : Retarget L g)

abbrev η := L.ηT.seq t.F

lemma detect {X} : DetectInto t.η.toAF X ↔ DetectInto L.η X := by
  simp only [DetectInto, η, TFun.seq_toSTFun, STFun.seq_toAF,
    AF.seq_map, t.equiv.faithful.map_eq_zero]

@[instance_reducible]
def over : g.Over where
  C := L.C
  ηT := t.η
  exact := L.exact.seq t.equiv.exact
  rightExact_left := L.rightExact_left
  deg := L.deg
  deg_exact := L.deg_exact
  tors_max' X := by
    obtain ⟨U,h,p⟩ := L.tors_max' X
    exact ⟨U, t.F.map_isZero h, fun V z => p V (t.equiv.faithful.of_map_isZero z)⟩
  cover' X := by
    simpa only [t.detect] using L.cover' X
  unit_bundle' := t.detect.mpr L.unit_bundle'
  deg_pos' X z := L.deg_pos' X (t.equiv.faithful.of_map_isZero z)
  exact_left' A h := L.exact_left' A (t.detect.mp h)
  bundle_tensor' := by simpa only [t.detect] using L.bundle_tensor'
  deg_tensor' A X h := by
    rw [L.deg_tensor' A X (t.detect.mp h)]
    erw [t.rank,t.rank]

abbrev R := t.over.toArith

@[instance_reducible]
def push : Map L t.R where
  c := AF.id _
  g := t.F.toAF
  fiber := .refl _
  exactC := (AF.IsEquiv.id _).exact
  exactG := t.equiv.exact
  isBundle {_} h := ⟨t.detect.mpr h.detectInto⟩
  tc := (TFun.id _).monoidal
  tg := t.F.monoidal
  fiber_mul X Y := by
    change _ ≫ₐ t.R.η.map (aid _) ≫ₐ aid _ = aid _ ⊗ₐ aid _ ≫ₐ _
    erw [AF.map_aid, Mor.aid_seq, Mor.seq_aid, tMap_aid, Mor.aid_seq]
    rfl
  fiber_unit := by
    change _ ≫ₐ t.R.η.map (aid _) ≫ₐ aid _ = _
    erw [AF.map_aid, Mor.aid_seq, Mor.seq_aid]
    rfl
  rank_eq := t.rank
  deg_eq _ := rfl

theorem push_eqv : t.push.IsEquiv := ⟨.id _, t.equiv⟩

theorem compatible [L.Compatible] : t.R.Compatible :=
  have h := t.push.inverse_isEquiv t.push_eqv
  Map.Slice.compatible (m := t.push.inverse t.push_eqv)
    ⟨fun _ => h.c.sub_surjective, fun _ => h.g.sub_surjective⟩

theorem pushSlice : t.push.Slice :=
  ⟨fun _ => t.push_eqv.c.sub_surjective, fun _ => t.push_eqv.g.sub_surjective⟩

variable {A : TFun g.G L.G}

theorem exists_of_equiv (h : A.IsEquiv) (k : ∀ X, L.rank (A X) = g.rank X) :
    ∃ s : Retarget L g, Nonempty (TI (A.seq s.F) (.id g.G)) := by
  refine ⟨⟨A.inverse h, .of_inverse (A.ε h).symm.toAI (A.η h).symm.toAI, fun Y => ?_⟩,
    ⟨(A.η h).symm⟩⟩
  exact (k _).symm.trans (L.rank_iso ((A.ε h).app Y))

variable (i : TI (A.seq t.F) (.id g.G)) {X Y : g.G}

def widen (p : Form (A X)) : t.R.Form X := (t.push.form p).reframe (i.app X)

theorem widen_d (h : A.Exact) (p : Form (A X)) (b : Sb X) :
    (t.widen i p).d b = p.d (A.sub b) := by
  unfold widen
  rw [Form.d_reframe]
  have e := i.toAI.pull_sub b
  erw [h.seq_sub, AF.id_sub] at e
  erw [e]
  exact t.pushSlice.cutExact.preserves_d p _

theorem widen_tensor (p : Form (A X)) (q : Form (A Y)) :
    t.widen i ((p.tensor q).reframe (A.mul ..)) = (t.widen i p).tensor (t.widen i q) := by
  unfold widen
  erw [AddMap.form_reframe, TMap.form_tensor, Form.tensor_reframe,
    ← Form.reframe_trans, ← Form.reframe_trans]
  apply congrArg
  apply IsoA.ext
  erw [IsoA.trans_hom, IsoA.trans_hom, ← Mor.seq_assoc]
  exact (i.mul X Y).trans (Mor.seq_aid _)

theorem widen_bip (p : Form (A X)) (q : Form (A Y)) :
    t.widen i ((p.bip q).reframe (A.bipIso ..).symm) = (t.widen i p).bip (t.widen i q) := by
  unfold widen
  erw [AddMap.form_reframe, Form.bip_reframe, ← AddMap.form_bip,
    ← Form.reframe_trans, ← Form.reframe_trans]
  apply congrArg
  have e := i.toAI.app_bip X Y
  erw [AF.id_bipIso, IsoA.trans_refl, AF.seq_bipIso] at e
  erw [e, IsoA.trans_assoc, ← IsoA.trans_assoc, (t.F.iso (A.bipIso X Y)).symm_trans_self,
    IsoA.refl_trans]
  rfl

end Retarget

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
