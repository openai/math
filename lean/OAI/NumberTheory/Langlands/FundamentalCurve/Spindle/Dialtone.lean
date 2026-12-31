module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Stud
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.CopyRel
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.ColLeg

/-!
# A stud at a port output
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

section
open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

attribute [local instance_reducible] Sheet.col

private lemma inc_one {X : C} (s : Sheet S X) : (s.col .one).inc = s.inc :=
  seat_one s

private lemma inc_plus {X : C} (s : Sheet S X) (c d : Col) :
    (s.col (c.plus d)).inc = bip.map (s.col c).inc (s.col d).inc ≫ₐ
      ((S.table s.w).bipIso (c.eval s.E) (d.eval s.E)).inv := by
  apply bip.ext_out
  · erw [Tied.left s c d, ← Mor.seq_assoc bip.inl, bip.inl_map, Mor.seq_assoc _ bip.inl,
      AF.bipIso_inl_inv (S.table s.w) (c.eval s.E) (d.eval s.E)]
    rfl
  · erw [Tied.right s c d, ← Mor.seq_assoc bip.inr, bip.inr_map, Mor.seq_assoc _ bip.inr,
      AF.bipIso_inr_inv (S.table s.w) (c.eval s.E) (d.eval s.E)]
    rfl

namespace Tab
variable {C : Ac.{0}} [Abel C] {X Y : C}

def col (a : Tab X Y) : (c : Col) → Tab (c.eval X) (c.eval Y)
  | .one => a
  | .zero => ⟨0,0,0⟩
  | .plus c d => (a.col c).plus (a.col d)

lemma col_rel (a : Tab X Y) (c : Col) :
    (a.col c).rel = copyRel c a.rel := by
  induction c with
  | one => rfl
  | plus c d h k => rw [col,plus_rel,h,k]; rfl
  | zero =>
    ext x y
    change El (0:C) at x y
    rw [Subsingleton.elim x 0,Subsingleton.elim y 0]
    exact iff_of_true (RelA.zero _) (RelA.zero _)
end Tab
end

open scoped Ac
open ArithmeticIntersections Filter Topology Var Arith
variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
variable {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
open Mirror
namespace Socket
variable {X : Raw U R} (q : Socket X)

@[instance_reducible] def col (c : Col) : Socket (c.eval X) :=
  ⟨c.eval q.base, (congrArg c.eval q.strict).trans (strict_amber_col q.base c).choose⟩

@[instance_reducible] def word (w : Tree) : Socket (w.eval X) :=
  ⟨w.eval q.base, (congrArg w.eval q.strict).trans (strict_amber_word q.base w).choose⟩

end Socket

variable [U.CI] {N : Ac.{0}} [Tensor N] [TopologicalSpace G]
variable {M : ModeAlg} {π : TimeGroup G → M.Mat}
variable {b : Rack N U R} {r : Rig M b} {H : r.stage.Horizons}

namespace Transceiver

variable (t : Transceiver D π H)

variable {X Y X' Y' : Raw U R}
variable (q : Socket Y) (q' : Socket Y') (o : Port D q.base) (o' : Port D q'.base)

def output : t.A.Form Y := (t.form o).reframe q.iso.symm

lemma output_pin (B : Clear U R) (o : Port D B) :
    t.output (Socket.pin B) o = t.form o := Form.reframe_refl _

lemma output_plus (h : o.Valid) (k : o'.Valid) (e : o.c = o'.c) :
    t.output (q.plus q') (o.plus o') = (t.output q o).bip (t.output q' o') := by
  induction q using Socket.cases_pin
  induction q' using Socket.cases_pin
  rw [output_pin,output_pin]
  exact (t.output_pin ..).trans (t.plus _ _ h k e)

lemma output_tensor (h : o.Valid) (k : o'.Valid) :
    t.output (q.tensor q') (o.tensor o') = (t.output q o).tensor (t.output q' o') := by
  induction q using Socket.cases_pin
  induction q' using Socket.cases_pin
  rw [output_pin,output_pin]
  exact (t.output_pin ..).trans (t.tensor _ _ h k)

lemma col_mix (h : o.Valid) (c d : Col) :
    t.output (q.col (c.plus d)) (o.col (c.plus d)) =
      (t.output (q.col c) (o.col c)).bip (t.output (q.col d) (o.col d)) :=
  t.output_plus (q.col c) (q.col d) (o.col c) (o.col d) (t.law.col h _) (t.law.col h _) ((o.col_c c).trans (o.col_c d).symm)

lemma col_top (h : o.Valid) (z : (t.output q o).deg = 0) (c : Col) :
    (t.output (q.col c) (o.col c)).deg = 0 := by
  induction c with
  | one => exact z
  | zero => exact Dialect.dead_deg _
  | plus c d x y => erw [t.col_mix q o h, Form.deg_bip, x,y,add_zero]

attribute [local instance_reducible] Sheet.col

variable {q q' o o'}

abbrev Bridges (s : Sheet r.stage X) (q : Socket Y) (o : Port D q.base) (a : Port D (Base b s.w))
    (u : Tab X Y) :=
  t.Stud (Socket.room b s.w s.E) q (t.sound a s.E) (t.output q o) s.inc u

variable {s : Sheet r.stage X} {a : Port D (Base b s.w)} {u : Tab X Y}

lemma bridges_tensor {s' : Sheet r.stage X'} {a' : Port D (Base b s'.w)} {u' : Tab X' Y'}
    (h : t.Bridges s q o a u) (k : t.Bridges s' q' o' a' u')
    (ho : o.Valid) (ko : o'.Valid) (ha : a.Valid) (ka : a'.Valid) :
    t.Bridges (s.tensor s') (q.tensor q') (o.tensor o') (a.tensor a') (u.tensor u') := by
  have w := (h.tensor k).reframe (r.stage.join ..) (Socket.join ..)
  rw [t.sound_tensor ha ka,← t.output_tensor q q' _ _ ho ko] at w
  exact w

lemma bridges_col (h : t.Bridges s q o a u) (ho : o.Valid) (c : Col) :
    t.Bridges (s.col c) (q.col c) (o.col c) a (u.col c) := by
  induction c with
  | zero => exact Dialect.dead ..
  | one =>
    rw [Bridges,inc_one]
    exact h
  | plus c d h k =>
    have w := (h.plus k).reframe ((r.stage.table s.w).bipIso (c.eval s.E) (d.eval s.E)).symm
      (Socket.couple r s.w (c.eval s.E) (d.eval s.E))
    erw [← t.sound_pair a (c.eval s.E) (d.eval s.E), ← Form.reframe_trans,
      IsoA.self_trans_symm, Form.reframe_refl] at w
    rw [Bridges,inc_plus,t.col_mix q o ho]
    exact w

lemma output_price (q : Socket Y) (o : Port D q.base) (ho : o.Valid)
    (e : IsoA Y (amber U R q.base)) (he : e.IsRefl) (K) :
    (t.output q o).d K = o.d (e.hom.push K) := by
  rw [he.unique q.is_strict]
  induction q using Socket.cases_pin
  erw [output_pin,t.degree _ ho,Socket.iso,IsoA.ofEq_rfl,IsoA.refl_hom,Mor.aid_push]

end Transceiver

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
