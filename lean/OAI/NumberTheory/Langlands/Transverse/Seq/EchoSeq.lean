module

public import OAI.NumberTheory.Langlands.Transverse.Echo
public import OAI.NumberTheory.Langlands.ETFun.Retracts.ERetractsStage
public import OAI.NumberTheory.Langlands.UFrame.SeqDiagonal

/-!
# Echo from bounded sequences and a germ retraction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse.Seq

open scoped Ac


open Filter

variable {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
    {U : UFrame ℕ} {I : Type} {l : Filter I}

abbrev pool (U : UFrame ℕ) (C : Ac.{0}) [Abel C] [Measured C] :=
  U.SeqCat (fun _ => C)

variable {G : ETFun l (pool U C) C}

lemma anchor_e (h : G.Retracts (U.diagT C)) (X Y : C) :
    ∀ᶠ i in l, ((h.anchor X).mul (h.anchor Y)).e i = (h.anchor (X ⊗ₒ Y)).e i := by
  filter_upwards [h.anchor_mul X Y, G.map_aid ((U.diagT C) (X ⊗ₒ Y))] with i a b
  change _ = _ ≫ₐ G.map (aid ((U.diagT C) (X ⊗ₒ Y))) i at a
  erw [b,Mor.aid_seq,Mor.seq_aid] at a
  exact a.symm

set_option backward.isDefEq.respectTransparency.types false in
structure Frame (G : ETFun l (pool U C) C) (X : ℕ → C) (X' : I → C) where
  b : (U.seqSub (fun _ => C)).mem X
  w : G.Frame ⟨X,b⟩ X'

namespace Frame

variable {X Y : ℕ → C} {X' Y' : I → C}

abbrev o (x : Frame G X X') : pool U C := ⟨X,x.b⟩

def diag (h : G.Retracts (U.diagT C)) (X : C) : Frame G (fun _ => X) (fun _ => X) :=
  ⟨((U.diagT C) X).2,h.anchor X⟩

variable (x : Frame G X X') (y : Frame G Y Y')

def mul : Frame G (fun n => X n ⊗ₒ Y n) (fun i => X' i ⊗ₒ Y' i) :=
  ⟨(x.o ⊗ₒ y.o).2,x.w.mul y.w⟩

abbrev Link (f : ∀ n, Mor (X n) (Y n)) : (∀ i, Mor (X' i) (Y' i)) → Prop :=
  x.w.Link y.w (U.seqMor x.o y.o f)

end Frame

def echo [l.NeBot] [CountableInterFilter l] (h : G.Retracts (U.diagT C))
    (bat : ∀ X : pool U C, (∀ n, len C (X.val n) = 1) → ∀ᶠ i in l, len C (G X i) = 1)
    (eqm : ∀ (X Y : pool U C) (f g : ∀ n, Mor (X.1 n) (Y.1 n)),
      (∀ᶠ n in atTop, f n = g n) →
      ∀ᶠ i in l, G.map (U.seqMor X Y f) i = G.map (U.seqMor X Y g) i) :
    Echo (len C) where
  I := I
  u := l
  proper := inferInstance
  countable := inferInstance
  Frame := Frame G
  diag := Frame.diag h
  mul := Frame.mul
  Link := Frame.Link
  battery X hX := by
    let Y : pool U C := ⟨X, 1, .of_forall fun n => (hX n).le⟩
    exact ⟨G Y, ⟨Y.2, G.idFrame Y⟩, bat Y hX⟩
  arrow x y _ := x.w.exists_arrow y.w _
  equal {_ _ _ _ x y _ _ _ _} hf hg e := by
    filter_upwards [hf,hg,y.w.iso, eqm x.o y.o _ _ e] with i a b c d
    rw [← c.cancel_right, a, b, d]
  ident x := x.w.ident
  zero x y := x.w.zero y.w
  seq hf hg := hf.seq hg
  tensor hf hg := hf.tensor hg
  assoc x y z := x.w.assoc y.w z.w
  pair {X Y Z W} f := by
    change ((h.anchor X).mul (h.anchor Y)).Link ((h.anchor Z).mul (h.anchor W))
      ((U.diagT C).map f) (fun _ => f)
    filter_upwards [anchor_e h X Y,anchor_e h Z W,h.anchor_map f] with i a b c
    rw [a,b]; exact c

theorem nonempty_echo {B : Ac.{0}} [Tensor B] [Abel B] [Measured B]
    (F : TFun (pool U C) B) {D : TFun C B}
    (a : TI ((U.diagT C).seq F) D) (h : D.HasEMeasuredRetract)
    (bat : ∀ X : pool U C, (∀ n, len C (X.val n) = 1) → len B (F X) = 1)
    (eqm : ∀ (X Y : pool U C) (f g : ∀ n, Mor (X.1 n) (Y.1 n)),
      (∀ᶠ n in atTop, f n = g n) → F.map (U.seqMor X Y f) = F.map (U.seqMor X Y g)) :
    Nonempty (Echo (len C)) := by
  obtain ⟨I,l,_,_,⟨r⟩⟩ := h
  let x (X : pool U C) := r.g.idFrame (F X)
  exact ⟨echo (r.ret.restage x a)
    (fun X hX => (r.length _).mono fun _ e => e.trans (bat X hX))
    (fun X Y f g hfg =>
      (ETFun.stage_map F x _).equal (ETFun.stage_map F x _) (eqm X Y f g hfg))⟩

end OAI.NumberTheory.Langlands.Transverse.Seq
