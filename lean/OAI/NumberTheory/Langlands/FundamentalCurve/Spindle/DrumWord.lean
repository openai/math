module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.DrumTensor
public import OAI.NumberTheory.Langlands.FundamentalCurve.SheetCol
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Grade

/-!
# Drums on words
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable {ι : Type}

namespace Tree

lemma axis_bijective (w : Tree) : Function.Bijective (w.axis (ι := ι)) := by
  induction w with
  | leaf => exact ⟨fun _ _ h => congrFun h (), fun f => ⟨f (),rfl⟩⟩
  | pair u v ih jh =>
    constructor
    · rintro ⟨i,j⟩ ⟨k,l⟩ h
      obtain rfl : i = k := ih.1 (funext fun a => congrFun h (Sum.inl a))
      obtain rfl : j = l := jh.1 (funext fun a => congrFun h (Sum.inr a))
      rfl
    · intro f
      obtain ⟨i,hi⟩ := ih.2 (fun a => f (.inl a))
      obtain ⟨j,hj⟩ := jh.2 (fun a => f (.inr a))
      refine ⟨toLex (i,j),?_⟩
      funext a; cases a with
      | inl a => exact congrFun hi a
      | inr a => exact congrFun hj a

def axes (w : Tree) : w.choice ι ≃ (w.pos → ι) := Equiv.ofBijective w.axis w.axis_bijective

def route {w v : Tree} (e : w.pos ≃ v.pos) : w.choice ι ≃ v.choice ι :=
  w.axes.trans ((Equiv.arrowCongr e (Equiv.refl _)).trans v.axes.symm)

lemma axis_route {w v : Tree} (e : w.pos ≃ v.pos) (i : w.choice ι) :
    v.axis (route e i) = fun a => w.axis i (e.symm a) :=
  v.axes.apply_symm_apply _

end Tree

variable {X Y : C}

def boxTab (p : ι → Tab X Y) (w : Tree) (l : w.pos → ι) :
    Tab (w.eval X) (w.eval Y) where
  T := w.shape.eval (fun i => (p (l i)).T)
  f := w.shape.map (fun i => (p (l i)).f)
  g := w.shape.map (fun i => (p (l i)).g)

variable [Fintype ι] [LinearOrder ι]

namespace Drum

open CategoryTheory.Langlands

variable (d : Drum S ι X Y)

def crate (w : Tree) (i : w.choice ι) : Tab (w.eval X) (w.eval Y) :=
  boxTab (fun k => Tab.of (d.g.cut k)) w (w.axis i)

def wordMean : (w : Tree) → w.choice ι → M.Sq (d.s.word w).slot
  | .leaf, i => d.μ i
  | .pair u v, i => Matrix.fromBlocks (wordMean u (ofLex i).1) 0 0 (wordMean v (ofLex i).2)

@[instance_reducible]
def word [TensorExact C] (w : Tree) :
    Drum S (w.choice ι) (w.eval X) (w.eval Y) where
  s := d.s.word w
  g := w.grade d.g
  μ := d.wordMean w

variable [Abel N] [Measured N] [Measured C] [TensorMeasured C] [Booth S]

omit [Abel N] [Measured N] [Booth S] in
lemma word_pair (u v) : d.word (Tree.pair u v) = (d.word u).tensor (d.word v) := rfl

lemma Good.word {d : Drum S ι X Y} (h : d.Good) (w : Tree) : (d.word w).Good := by
  induction w with
  | leaf => exact h
  | pair u v ih jh => exact ih.tensor jh

lemma Good.contains {d : Drum S ι X Y} (h : d.Good) (w : Tree) (i : w.choice ι) :
    ContainsCell (d.word w).s ((d.word w).g.cut i) (d.crate w i).rel := by
  induction w with
  | leaf =>
    change ContainsCell d.s (d.g.cut i) (Tab.of (d.g.cut i)).rel
    rw [Tab.rel_of]
    exact ⟨h.cell _,h.cell _,le_rfl,rfl,rfl⟩
  | pair u v ih jh =>
    obtain ⟨i,j⟩ := i
    exact ContainsCell.tensor (h.word u).board (h.word v).board (ih i) (jh j)

end Drum
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
