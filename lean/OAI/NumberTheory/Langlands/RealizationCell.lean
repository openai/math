module

public import OAI.NumberTheory.Langlands.Requests
public import OAI.NumberTheory.Langlands.LMS.Section
public import OAI.NumberTheory.Langlands.LMSStable
public import OAI.NumberTheory.Langlands.LMS.Test
import OAI.NumberTheory.Langlands.TFun.Frame.CartSquare

/-!
# Presentations of labelled rows as cells

Two structural facts:
* A section on old rows extends naturally to labelled rows, zero at sensors
  (assuming section zero on the unit).
* Any split test at a cell is, up to an automorphism, a split test at the old
  factor crossed with zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac SG

section
variable {C D : Ac} [Tensor C] [Rows C] [Tensor D] [Rows D] {A B : Row C}

lemma RowFun.shear_square (F : RowFun C D) (h : A.Same B) (f : Mor A.obj B.obj) :
    (F.sumIso h).trans (F.rowIso (.shear h f)) =
    (Row.Iso.shear (F.same h) (F.map f)).trans (F.sumIso h) := by
  have he := (TFun.Frame.lifts_refl F.toTFun f).shear.eq
  simp [TFun.Frame.sum, TFun.Frame.refl, bip.iso] at he
  exact Row.Iso.ext he

universe u

variable {C' D' : Ac.{u}} [Tensor C'] [Rows C'] [Tensor D'] [Rows D']

lemma LMS.stable_pull_iff (M : LMS D') (F : RowFun C' D')
    {X Y : Row C'} (h : X.Same Y) (x : (M.pull F) X) (f) (y : (M.pull F) Y) :
    (M.pull F).Stable h x f y ↔ M.Stable (F.same h) x (F.map f) y := by
  rw [Stable, Stable, pull_act, pull_sum, ← M.act_trans, F.shear_square,
      M.act_trans, M.act_inj]

lemma LMS.act_assoc_symm (M : LMS C) {E} (x : M A) (y : M B) (z : M E) :
    M.act (Row.Iso.mulAssoc ..).symm (M.mul x (M.mul y z)) =
    M.mul (M.mul x y) z := by
  rw [← M.act_mulAssoc, M.act_symm_act]

def Row.Iso.turnThree (P Q R : Row C) : (P * (Q * R)).Iso (Q * (P * R)) :=
  (Row.Iso.mulAssoc ..).symm.trans <|
    ((Row.Iso.mulComm ..).mul (.refl _)).trans (.mulAssoc ..)

def Row.Iso.middleFour (P Q R S : Row C) :
    (P * Q * (R * S)).Iso (P * R * (Q * S)) :=
  (Row.Iso.mulAssoc ..).trans <|
    ((Row.Iso.refl _).mul (Row.Iso.turnThree ..)).trans (Row.Iso.mulAssoc ..).symm

lemma LMS.act_middleFour (M : LMS C) {P Q R S}
    (x : M P) (y : M Q) (z : M R) (w : M S) :
    M.act (.middleFour ..) (M.mul (M.mul x y) (M.mul z w)) =
      M.mul (M.mul x z) (M.mul y w) := by
  simp only [Row.Iso.middleFour, Row.Iso.turnThree, M.act_trans, M.act_mulAssoc, M.act_mul, M.act_refl,
    M.act_assoc_symm, M.act_mulComm]

end

namespace LabelCat

variable {C : Ac.{0}} [Tensor C] [Rows C] {G : SG.{0,0}}
  (L : LabelCat C G) [L.Law]
  {A B : Row C} {s t : G}

def present (D : Row L.cat) : (L.cell D.lBase D.lLab).Iso D :=
  Row.lIso _ _ (.lUnit D.lLab) (.mulOne D.lBase)

lemma sameCell (h : A.Same B) (s : G) : (L.cell A s).Same (L.cell B s) :=
  (L.inclR.same h).mul .rfl

def cellSum (h : A.Same B) (s : G) :
    (L.cell h.sum s).Iso (L.sameCell h s).sum :=
  ((L.inclR.sumIso h).symm.mul (.refl _)).trans (.sumMul ..)

def cellMul (A B : Row C) (s t : G) :
    (L.cell A s * L.cell B t).Iso (L.cell (A * B) (s ⋄₉ t)) :=
  (Row.Iso.middleFour ..).trans ((L.inclR.mulIso A B).mul (L.sensorMul s t))

def cellOld (A : Row C) : (L.cell A G.one).Iso (L.inclR.row A) :=
  ((Row.Iso.refl _).mul L.sensorUnit.symm).trans (.mulOne ..)

def cellSensor (s : G) : (L.cell 1 s).Iso (L.sensorRow s) :=
  (L.inclR.unitIso.symm.mul (.refl _)).trans (.oneMul ..)

variable (M : LMS L.cat)

lemma act_cellSum (h : A.Same B) (x : (M.pull L.inclR) A) (y : (M.pull L.inclR) B)
    (z : M (L.sensorRow s)) :
    M.act (L.cellSum h s) (M.mul ((M.pull L.inclR).sum h x y) z) =
      M.sum (L.sameCell h s) (M.mul x z) (M.mul y z) := by
  rw [cellSum, M.act_trans, M.act_mul, M.pull_sum, M.act_symm_act, M.act_refl, M.act_sumMul]

lemma act_cellMul (x : (M.pull L.inclR) A) (y : (M.pull L.inclR) B)
    (z : M (L.sensorRow s)) (w : M (L.sensorRow t)) :
    M.act (L.cellMul A B s t) (M.mul (M.mul x z) (M.mul y w)) =
    M.mul ((M.pull L.inclR).mul x y) (M.act (L.sensorMul s t) (M.mul z w)) := by
  rw [cellMul, M.act_trans, M.act_middleFour, M.act_mul, M.pull_mul]

lemma act_cellOld (x : (M.pull L.inclR) A) :
    M.act (L.cellOld A) (M.mul x 0) = x := by
  rw [cellOld, M.act_trans, M.act_mul, M.act_zero, M.act_refl, M.act_mulOne]

lemma act_cellSensor (x : M (L.sensorRow s)) :
    M.act (L.cellSensor s) (M.mul 0 x) = x := by
  rw [cellSensor, M.act_trans, M.act_mul, M.act_zero, M.act_refl, M.act_oneMul]

/-- Cell arrows are sums of tensors. -/
@[elab_as_elim] lemma cell_arrows {P : Mor (L.cell A s).obj (L.cell B t).obj → Prop}
    (a) (z : P 0) (u : ∀ b c, P b → P c → P (b + c))
    (v : ∀ (f : Mor A.obj B.obj) (g : GA s t),
      P (L.inclR.map f ⊗ₐ (L.sensorMap g).hom)) : P a := by
  refine L.mor_induction (L.cell A s).pure (L.cell B t).pure a z u ?_
  intro g f
  change GA (G.one ⋄₉ s) (G.one ⋄₉ t) at g
  change Mor (A.obj ⊗ₒ tUnit C) (B.obj ⊗ₒ tUnit C) at f
  let g' := (GA.lUnit s).inv ≫₉ g ≫₉ GA.lUnit t
  let f' := (tRUnit A.obj).inv ≫ₐ f ≫ₐ (tRUnit B.obj).hom
  have hg : GA.id G.one ⊗₉ g' = g := by
    simpa [g'] using congrArg (· ≫₉ (GA.lUnit t).inv) (GA.lUnit_nat g')
  have hf : f' ⊗ₐ aid (tUnit C) = f := by
    simpa [f'] using congrArg (· ≫ₐ (tRUnit B.obj).inv) (tRUnit_nat f')
  have he := v f' g'
  have hi : L.inclR.map f' = _ := L.incl_map f'
  rw [hi, L.sensorMap_hom, L.single_tensor] at he
  rwa [← hg, ← hf]

section

variable {M} (p : (M.pull L.inclR).Section)

lemma cell_same_old (h : (L.cell A s).Same (L.cell B t)) : A.Same B :=
  (Row.Iso.mulOne A).symm.same.trans (h.lBase.trans (Row.Iso.mulOne B).same)

def block (A : Row C) (s : G) : M (L.cell A s) := M.mul (p A) 0

private lemma stable (h : (L.cell A s).Same (L.cell B t)) (a) :
    M.Stable h (L.block p A s) a (L.block p B t) := by
  refine L.cell_arrows a (M.stable_zero ..) (fun _ _ hx hy => hx.add hy) ?_
  intro f g
  have hf : (M.pull L.inclR).Stable (L.cell_same_old h) (p A) f (p B) := by
    rw [LMS.Stable, ← p.sum, p.act]
  rw [M.stable_pull_iff] at hf
  exact hf.tensor (M.stable_zero_zero (L.sensorMap g).same _)

private lemma act_block (e : (L.cell A s).Iso (L.cell B t)) :
    M.act e (L.block p A s) = L.block p B t := by
  apply le_antisymm ((M.stable_iso ..).mp (L.stable p _ _))
  simpa only [M.act_act_symm] using M.act_mono e
    ((M.stable_iso _ _ e.symm).mp (L.stable p ..))

def edgeSection (D : Row L.cat) : M D :=
  M.act (L.present D) (L.block p ..)

private lemma edge_eq {D} (e : (L.cell A s).Iso D) :
    L.edgeSection p D = M.act e (M.mul (p A) 0) := by
  have h := L.act_block p (e.trans (L.present D).symm)
  rw [edgeSection, ← h, M.act_trans, M.act_act_symm, block]

def cellSection : M.Section where
  val := L.edgeSection p
  act {D E} e := by
    rw [L.edge_eq p ((L.present D).trans e), M.act_trans]
    rfl
  sum {D E} h := by
    let i := L.present D
    let j : (L.cell E.lBase D.lLab).Iso E :=
      ((Row.Iso.refl _).mul (L.sensorMap (.link h.lLab))).trans (L.present E)
    let k := h.lBase
    rw [L.edge_eq p ((L.cellSum k _).trans (i.sum j _)), L.edge_eq p i, L.edge_eq p j]
    rw [p.sum, M.act_trans, L.act_cellSum, M.act_sum]
  mul D E := by
    let i := L.present D
    let j := L.present E
    let k := L.cellMul D.lBase E.lBase D.lLab E.lLab
    rw [L.edge_eq p (k.symm.trans (i.mul j)), L.edge_eq p i, L.edge_eq p j]
    rw [p.mul, M.act_trans, ← M.act_mul]
    apply congrArg
    apply M.act_injective k
    rw [M.act_act_symm, L.act_cellMul, M.mul_zero_zero, M.act_zero]

lemma cellSection_cell (A : Row C) (s : G) :
    L.cellSection p (L.cell A s) = M.mul (p A) 0 :=
  (L.edge_eq p (.refl _)).trans (M.act_refl _)

lemma cellSection_old (A) : L.cellSection p (L.inclR.row A) = p A :=
  (L.edge_eq p (L.cellOld A)).trans (L.act_cellOld ..)

lemma cellSection_sensor (s) : L.cellSection p (L.sensorRow s) = 0 := by
  let N := M.pull L.inclR
  have hu : p 1 = 0 := (N.mul_inj_right (p 1)).mp <| by
    apply N.act_injective (.mulOne 1)
    rw [← p.mul, p.act, N.act_mulOne]
  rw [← (L.cellSection p).act (L.cellSensor s), L.cellSection_cell, hu, M.mul_zero_zero,
      M.act_zero]

end

open LMS

variable {D : Row L.cat}

private def Shape (m : Test D) (A : Row C) (s : G) : Prop :=
  ∃ (e : (L.cell A s).Iso D) (y : Test A),
    ∀ M : LMS L.cat, m.eval M = M.act e (M.mul (y.eval (M.pull L.inclR)) 0)

private lemma reshape {m : Test D} (h : L.Shape m A s)
    (j : (L.cell B t).Iso D) : L.Shape m B t := by
  obtain ⟨e, y, h⟩ := h
  let k := j.trans e.symm
  let i : B.Iso A := (.trans (Row.Iso.mulOne B).symm (k.lBase.trans (.mulOne A)))
  let f : GA t s := (GA.lUnit t).inv ≫₉ GA.link k.same.lLab ≫₉ GA.lUnit s
  refine ⟨((L.inclR.rowIso i).mul (L.sensorMap f)).trans e, .act i.symm y, fun M => ?_⟩
  rw [h, M.act_trans, M.act_mul, M.act_zero, Test.eval, M.pull_act, L.inclR.rowIso_symm,
      M.act_act_symm]

lemma test_cell (m : Test D) (j : (L.cell A s).Iso D) :
    ∃ (e : (L.cell A s).Iso D) (y : Test A),
      ∀ M : LMS L.cat, m.eval M = M.act e (M.mul (y.eval (M.pull L.inclR)) 0) := by
  change L.Shape m A s
  induction m generalizing A s with
  | zero =>
    refine ⟨j, .zero _, fun M => ?_⟩
    rw [Test.eval, Test.eval, M.mul_zero_zero, M.act_zero]
  | shift m r ih =>
    obtain ⟨e, y, h⟩ := ih j
    refine ⟨e, y.shift r, fun M => ?_⟩
    rw [Test.eval, h, Test.eval, M.shift_mul, M.act_shift]
  | act g m ih =>
    obtain ⟨e, y, h⟩ := ih (j.trans g.symm)
    exact ⟨e.trans g, y, fun M => by rw [Test.eval, h, M.act_trans]⟩
  | @sum D E k m n u v =>
    obtain ⟨e, x, hx⟩ := u (L.present D)
    obtain ⟨f, y, hy⟩ := v (((Row.Iso.refl _).mul (L.sensorMap (.link k.lLab))).trans (L.present E))
    refine L.reshape ⟨(L.cellSum k.lBase _).trans (e.sum f _), Test.sum k.lBase x y, fun M => ?_⟩ j
    rw [Test.eval, hx, hy, Test.eval, M.act_trans, L.act_cellSum, M.act_sum]

end LabelCat
end OAI.NumberTheory.Langlands
