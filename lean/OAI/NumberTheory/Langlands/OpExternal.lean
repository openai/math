module

public import OAI.NumberTheory.Langlands.TFun.Coeff
public import OAI.NumberTheory.Langlands.OpLength
public import OAI.NumberTheory.Langlands.TensorOp
import OAI.NumberTheory.Langlands.AcBasic

/-! Externality and transposing finite diagrams. -/

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open Law

variable {C A : Ac.{0}}

namespace RetroExternal

def fmt {ι : Type} (p : Fmt C ι) : Fmt C.op ι :=
  ⟨p.tgt.op, p.src.op, fun i => (p.arr i).op⟩

def test (t : Test C A) : Test C.op A.op :=
  ⟨t.n, fmt t.left, fmt t.right⟩

def check : Check C A → Check C.op A.op
  | .tail X => .head X.op
  | .head X => .tail X.op
  | .identity X => .identity X.op
  | .add f g => .add f.op g.op
  | .comp f g => .comp g.op f.op
  | .test t => .test (test t)

def chart (p : BiChart C.op A.op) : BiChart C A where
  tail X := (p.head X.op).unop
  head X := (p.tail X.op).unop
  arr f := (p.arr f.op).unop

theorem transpose {X Y V W : A}
    (a : Mor X V) (b : Mor X W) (c : Mor Y V) (d : Mor Y W) :
    (bip.desc (bip.lift a b) (bip.lift c d)).op =
      bip.desc (bip.lift a.op c.op) (bip.lift b.op d.op) := by
  change bip.lift (bip.desc a.op b.op) (bip.desc c.op d.op) = _
  apply bip.ext_in <;> simp [bip.desc_seq]

variable [Tensor A]

theorem eval [Abel A] [Abel A.op] [Measured A] (p : BiChart C.op A.op) (t : Check C A) :
    p.eval (.id _) (check t) = (chart p).eval (.id _) t := by
  cases t <;> rw [check, BiChart.eval, BiChart.eval]
  case tail => rfl
  case head => rfl
  case comp =>
    rw [← len_rk_op (C := A), transpose]
    rfl
  all_goals rw [← len_rk_op (C := A)]; rfl

def back (L : TLaw C.op A.op) : TLaw C A :=
  fun t => L (test t)

theorem target (L : TLaw C.op A.op) (t : Check C A) :
    L.target (check t) = (back L).target t := by
  cases t <;> rw [check, TLaw.target, TLaw.target] <;> rfl

theorem real [Abel A] [Abel A.op] [Measured A]
    {L : TLaw C.op A.op} (h : Realizable L) :
    Realizable (back L) := by
  let f (r : Check C.op A.op → ℝ) (t : Check C A) := r (check t)
  have c : Continuous f := continuous_pi fun _ => continuous_apply _
  unfold Realizable
  rw [← show f L.target = _ from funext (target L)]
  apply Set.MapsTo.closure _ c h
  rintro _ ⟨p,rfl⟩
  exact ⟨chart p, (funext (eval p)).symm⟩

def action (S : ActionA C A) : ActionA C.op A.op where
  obj X a := (S X.unop a.unop).op
  map f g := (S.map f.unop g.unop).op
  map_aid _ _ := S.map_aid ..
  map_seq f f' g g' := S.map_seq f'.unop f.unop g'.unop g.unop
  add_map _ _ _ := S.add_map ..
  map_add _ _ _ := S.map_add ..
  assoc X a b := (S.assoc X.unop a.unop b.unop).op.symm
  assoc_nat f g h := (IsoA.inv_natural (S.assoc_nat f.unop g.unop h.unop)).symm
  unit X := (S.unit X.unop).op.symm
  unit_nat f := (IsoA.inv_natural (S.unit_nat f.unop)).symm

end RetroExternal

open RetroExternal

public theorem TFun.External.of_retro [Abel A] [Abel A.op] [Tensor A] [Measured A]
    [Abel C] [Abel C.op] [Tensor C] [Measured C] {j : TFun A C}
    (h : j.op.External) : j.External := by
  have eq : back (observe (.id _) j.op.toAF) = observe (.id _) j.toAF := by
    funext t
    exact len_rk_op (t.pair ((tensorBi C).pre (.id _) j.toAF))
  unfold External
  rw [← eq]
  exact real h

public theorem TFun.HC.of_retro [Abel A] [Abel A.op] [Tensor A] [Measured A]
    [Abel C] [Abel C.op] [Tensor C] [Measured C] {j : TFun A C}
    (h : j.op.HC) : j.HC := by
  intro D S L p
  let : Abel A.op.op := inferInstanceAs (Abel A)
  let L' := back (C := D.op) (A := A.op) L
  have p' : Compatible ((action S).restrict j.op) L' :=
    ⟨real p.realizable, fun t => p.balanced (test t)⟩
  have q := h p'
  exact ⟨real q.realizable, fun t => q.balanced (test t)⟩

end OAI.NumberTheory.Langlands
