module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Scroll
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Furnace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.SpliceHeat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.DrumTensor
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.EchoTensor

/-!
# Joining scrolls
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]

namespace Scroll
variable {ι : Type} [Fintype ι] [LinearOrder ι] {X Y : C}
variable {d : Drum S ι X Y}
variable {κ : Type} [Fintype κ] [LinearOrder κ] {X' Y' : C}
variable {d' : Drum S κ X' Y'} (a : Scroll d) (b : Scroll d')

variable [TensorMeasured C] (c : Scroll (d.tensor d'))

def pairK : ((_: Fin a.n) × Fin b.n) ≃ Fin c.n where
  toFun z := c.k.symm (toLex (a.k z.1,b.k z.2))
  invFun z := ⟨a.k.symm (ofLex (c.k z)).1, b.k.symm (ofLex (c.k z)).2⟩
  left_inv := by intro x; simp
  right_inv := by intro x; simp

def joint : Splice a.wrap d'.s where
  m _ := b.n
  right _ := b.F
  n := c.n
  F := c.F
  e := a.pairK b c
  graft i j := by
    have e : c.k (a.pairK b c ⟨i,j⟩) = toLex (a.k i,b.k j) := c.k.apply_symm_apply _
    rw [← c.lo,← c.hi,e]
    change ((d.g.tensor d'.g).cut _).ker = _ ∧ ((d.g.tensor d'.g).cut _).dom = _
    rw [Grading.tensor_ker, Grading.tensor_dom,a.lo,a.hi,b.lo,b.hi]
    exact ⟨sup_comm ..,sup_comm ..⟩

variable (ha : a.wrap.Valid) (hb : b.wrap.Valid)
include ha hb

lemma ok : (a.joint b c).Valid := ⟨ha, fun _ => hb⟩

variable [Abel N] [Measured N] [Booth S]

lemma echo_pair (x y : M.Probe (d.s.slot ⊕ d'.s.slot)) :
    c.wrap.echo x y = a.wrap.echo (x ∘ Sum.inl) (y ∘ Sum.inl) +
      b.wrap.echo (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  refine ((a.ok b c ha hb).echo x y).trans ?_
  congr 1
  change ∑ i, a.wrap.prob i * b.wrap.echo (x ∘ Sum.inr) (y ∘ Sum.inr) = _
  rw [← Finset.sum_mul,ha.sum_prob,one_mul]

variable {H : S.Horizons} (f : Furnace H)
include f

lemma valid_pair : c.wrap.Valid :=
  (a.ok b c ha hb).trunk f.mix f.pin

lemma heat_pair (x : M.Probe (d.s.slot ⊕ d'.s.slot)) :
    (heater H).heat c.wrap x =
      (heater H).heat a.wrap (x ∘ Sum.inl) + (heater H).heat b.wrap (x ∘ Sum.inr) := by
  have e := (a.ok b c ha hb).heated f.mix f.pin (x ∘ Sum.inl) (x ∘ Sum.inr)
  have z : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext i; cases i <;> rfl
  erw [z] at e
  refine e.trans ?_
  congr 1
  change ∑ i, a.wrap.prob i * (heater H).heat b.wrap (x ∘ Sum.inr) = _
  rw [← Finset.sum_mul,ha.sum_prob,one_mul]

end Scroll

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
