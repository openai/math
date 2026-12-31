module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Stack
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Pair

/-!
# A drum: grading with centers on a sheet

This defines the centered vertical price of all regularly split cuts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable {ι : Type} [Fintype ι] [LinearOrder ι]

variable (S ι) in
structure Drum (X Y : C) where
  s : Sheet S X
  g : Grading X Y ι
  μ : ι → M.Sq s.slot

namespace Drum

variable {X Y : C} (d : Drum S ι X Y)

abbrev block := d.g.split.block

abbrev waist (i) := Belt (d.block i)

abbrev atCut (i) := beltAt d.g.split i

def hit (i) (k : d.waist i) :=
  d.s.reg ((d.g.cut i).pull k.val)

def reg (K : Sb Y) :=
  d.g.split.Stable K ∧ ∀ i, d.hit i (d.atCut i K)

variable [Measured C]

def bill (i) (k : d.waist i) :=
  feeCell d.s (d.g.cut i) k.val - rk k • d.μ i

def cash (K : Sb Y) :=
  ∑ i, d.bill i (d.atCut i K)

def localPrice (P : M.Sq d.s.slot) (i) : Office (d.waist i) :=
  (cellPrice d.s (d.g.cut i) (d.block i) P).shift (M.eval (d.μ i) P)

def price (P : M.Sq d.s.slot) : Office (Sb Y) :=
  ⟨d.reg, fun K => M.eval (d.cash K) P⟩

structure Good : Prop where
  board : Board d.s
  cell : ∀ i, Cell d.s (d.g.cut i)
  net : ∀ i, sumCell d.s (d.g.cut i) = rk (d.block i) • d.μ i
  herm : ∀ i, (d.μ i).IsHermitian

lemma local_bill (P : M.Sq d.s.slot) (i) (k : d.waist i) :
    M.eval (d.bill i k) P = (d.localPrice P i).d k := by
  simp only [bill,localPrice,cellPrice, Office.shift, M.sub_eval, M.smul_eval,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [mul_comm]

lemma stack (P : M.Sq d.s.slot) :
    d.price P = Office.stack d.g.split (d.localPrice P) := by
  unfold price Office.stack
  congr 1
  funext K
  simp only [cash, M.sum_eval,LinearMap.sum_apply, d.local_bill]

namespace Good

variable {d} (h : d.Good)
include h

lemma lo (i) : d.hit i ⊥ := by
  rw [hit,RankIcc.val_bot, RelA.pull_bot]
  exact (h.cell i).lo

lemma bot : d.reg ⊥ :=
  ⟨d.g.split.stable_bot, fun i => by rw [atCut,beltAt_bot]; exact h.lo i⟩

variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]

lemma live_local {P : M.Sq d.s.slot} (hp : M.PSD P) (i) :
    (d.localPrice P i).Live := by
  refine Office.Live.shift ⟨h.lo i, - M.eval (d.s.g (d.g.cut i).ker) P, ?_⟩ _
  intro k hk
  simp only [cellPrice, feeCell,M.sub_eval,LinearMap.sub_apply]
  simpa only [zero_sub] using sub_le_sub_right
    (show M.eval (d.s.g ((d.g.cut i).pull k.val)) P ≤ 0 from Booth.laws.semistable hk hp)
    (M.eval (d.s.g (d.g.cut i).ker) P)

lemma live {P : M.Sq d.s.slot} (hp : M.PSD P) : (d.price P).Live := by
  rw [d.stack]
  exact Office.live_stack (h.live_local hp)

lemma call {P : M.Sq d.s.slot} (hp : M.PSD P) (J : CutTilt (Sb Y))
    (hJ : J.Uses d.reg) (z) :
    (d.price P).call J z =
      ∑ i, (d.localPrice P i).call (J.refMap (d.atCut i)) z := by
  rw [d.stack]
  exact Office.stack_call (h.live_local hp) _ (hJ.mono fun _ x => x.1) _

end Good
end Drum
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
