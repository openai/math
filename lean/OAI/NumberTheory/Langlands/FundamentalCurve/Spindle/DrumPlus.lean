module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Drum.DrumCol
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Drum.DrumReg
import OAI.NumberTheory.Langlands.Sb.Prod

/-!
# Direct sum of columns
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}


attribute [local instance_reducible] Sheet.col

open bip

variable {X Y Z W : C}

omit [Tensor C] in
lemma stable_prod {ι : Type} (d : Split X ι) (e : Split Y ι) (A : Sb X) (B : Sb Y) :
    (d.prod e).Stable (A.prod B) ↔ d.Stable A ∧ e.Stable B := by
  constructor
  · intro h
    constructor
    · intro s x hx
      simpa using (h s (show bip.pair x 0 ∈ A.prod B by simp [hx])).1
    · intro s y hy
      simpa using (h s (show bip.pair 0 y ∈ A.prod B by simp [hy])).2
  · rintro ⟨d,e⟩ s _ ⟨x,y⟩
    simp only [Split.proj_prod,map_apply,Sb.mem_prod,fst_pair,snd_pair]
    exact ⟨d _ x,e _ y⟩

omit [Tensor C] in
lemma pull_prod (R : RelA X Y) (S : RelA Z W) (A : Sb Y) (B : Sb W) :
    (R.prod S).pull (A.prod B) = (R.pull A).prod (S.pull B) := by
  ext x
  constructor
  · rintro ⟨_,⟨a,b⟩,l,r⟩; exact ⟨⟨_,a,l⟩,⟨_,b,r⟩⟩
  · rintro ⟨⟨y,a,l⟩,⟨z,b,r⟩⟩
    exact ⟨pair y z, by simp [a,b],by change (R.prod S) x _; simp; exact ⟨l,r⟩⟩

namespace Drum
variable {ι : Type} [Fintype ι] [LinearOrder ι] (d : Drum S ι X Y)
variable {c k : Col} (A : Sb (c.eval Y)) (B : Sb (k.eval Y))

lemma split_plus :
    (d.col (c.plus k)).g.split = (d.col c).g.split.prod (d.col k).g.split := rfl

lemma cut_plus (i) :
    (d.col (c.plus k)).g.cut i = ((d.col c).g.cut i).prod ((d.col k).g.cut i) := rfl

lemma at_plus (i) :
    ((d.col (c.plus k)).atCut i (A.prod B)).val =
      ((d.col c).atCut i A).val.prod ((d.col k).atCut i B).val := by
  change A.prod B ⊓ (d.col (c.plus k)).g.split.block i = _
  rw [d.split_plus, Split.block_prod, ← Sb.prod_inf]
  rfl

lemma pre_plus (i) :
    (d.col (c.plus k)).pre i (A.prod B) = ((d.col c).pre i A).prod ((d.col k).pre i B) := by
  rw [pre,d.at_plus,d.cut_plus,pull_prod]; rfl

variable [Abel N] [Measured N] [Measured C] [TensorMeasured C] [Booth S]

lemma reg_prod :
    (d.col (c.plus k)).reg (A.prod B) ↔ (d.col c).reg A ∧ (d.col k).reg B := by
  have q (i) : (d.col (c.plus k)).s.reg (((d.col c).pre i A).prod ((d.col k).pre i B)) ↔
      (d.col c).s.reg ((d.col c).pre i A) ∧ (d.col k).s.reg ((d.col k).pre i B) := plusReg ..
  simp only [reg_iff,d.split_plus,stable_prod,pre_plus,q,forall_and]
  exact and_and_and_comm

variable {A B d}

lemma Good.cash_prod (h : d.Good) (a : (d.col c).reg A) (b : (d.col k).reg B) :
    (d.col (c.plus k)).cash (A.prod B) = (d.col c).cash A + (d.col k).cash B := by
  rw [cash_eq,cash_eq,cash_eq,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have q {U V} (u : (d.col c).s.reg U) (v : (d.col k).s.reg V) :
      (d.col (c.plus k)).s.g (U.prod V) = (d.col c).s.g U + (d.col k).s.g V :=
    h.board.plusG u v
  rw [pre_plus, cut_plus,RelA.ker_prod,q ((h.col c).cell i).lo ((h.col k).cell i).lo,
    q ((reg_iff ..).mp a |>.2 i) ((reg_iff ..).mp b |>.2 i)]
  rw [Belt.ranks,Belt.ranks,Belt.ranks,at_plus,rk_bip,add_smul,add_sub_add_comm,
    add_sub_add_comm]
  rfl

variable (d)

omit [Abel N] [Measured N] [Measured C] [TensorMeasured C] [Booth S] in
lemma reg_one (K : Sb Y) : (d.col .one).reg K ↔ d.reg K :=
  and_congr Iff.rfl (forall_congr' fun _ => oneReg _)

omit [Abel N] [Measured N] [TensorMeasured C] [Booth S] in
lemma cash_one (K : Sb Y) : (d.col .one).cash K = d.cash K := by
  have q (U : Sb X) : (d.col .one).s.g U = d.s.g U := oneG U
  simp only [cash_eq,q]
  rfl

end Drum
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
