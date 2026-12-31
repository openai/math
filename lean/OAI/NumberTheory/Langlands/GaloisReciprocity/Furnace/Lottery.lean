module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sampling
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Likely
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Selection from likely support on both screens
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

open Surface

variable {K : Sky} {S : Static} {F : Surface K S}
variable {A : Alphabet} {P : F.Plan A} {δ : ℝ}


def Supported (d : P.Draw) (δ : ℝ) : Prop :=
  Plan.Support δ P.M (2*P.M / P.c) (F.cost P.side) P.boardPair d.y

structure Lottery (P : F.Plan A) (δ : ℝ) where
  Ω : Type
  p : FinLaw Ω
  draw : Ω → P.Draw
  ε : Ω → ℝ
  nonneg (w) : 0 ≤ ε w
  bill : p.expect ε ≤ P.budget
  ok (w) (hs : Supported (draw w) δ)
      (hm : ∀ i, (draw w).pick i ∈ (P.law i).support)
      (r : ℝ) (hr : ε w ≤ r * P.budget) : (draw w).Good δ r
  mem (w) (h : w ∈ p.support) (i) : (draw w).pick i ∈ (P.law i).support
  shift (g : ∀ i, Equiv.Perm (P.Ω i))
      (hg : ∀ i a, P.law i (g i a) = P.law i a) :
    ∃ f : Ω → Ω, (∀ w i, (draw (f w)).pick i = g i ((draw w).pick i)) ∧
      ∀ r, p.expect (fun w => r (f w)) = p.expect r
  board : Likely p δ fun w => Supported (draw w) δ
  lens {κ : Type} [Fintype κ] (X : Shape K) (D : κ → Shot) (hx : P.Target δ X D) :
    Likely p δ fun w => (draw w).Hit δ X D

namespace Lottery

variable (l : Lottery P δ)

include l in
theorem budget_nonneg : 0 ≤ P.budget :=
  (l.p.expect_nonneg (fun w _ => l.nonneg w)).trans l.bill

theorem select (h : P.Valid δ)
    {G : P.Draw → Prop} (g : Likely l.p δ fun w => G (l.draw w)) :
    ∃ d : P.Draw, d.Good δ (1 + δ) ∧ G d := by
  have b : 0 ≤ (1 + δ) * P.budget :=
    mul_nonneg (by linarith [h.pos]) l.budget_nonneg
  have e : l.p.expect l.ε ≤ (1 - δ/4) * ((1 + δ) * P.budget) := by
    rw [← mul_assoc]
    exact l.bill.trans (le_mul_of_one_le_left l.budget_nonneg
      (by nlinarith [h.pos,h.lt]))
  obtain ⟨w,m,s,c,r⟩ := l.board.select g h.pos h.lt l.nonneg b e
  exact ⟨l.draw w,l.ok w s (l.mem w m) _ r,c⟩

include l in
theorem both (h : P.Valid δ)
    (g : ∀ i, Equiv.Perm (P.Ω i))
    (hg : ∀ i a, P.law i (g i a) = P.law i a) :
    ∃ d d' : P.Draw, d.Good δ 3 ∧ d'.Good δ 3 ∧
      ∀ i, d'.pick i = g i (d.pick i) := by
  obtain ⟨f,r,t⟩ := l.shift g hg
  have b := l.budget_nonneg
  have e : l.p.expect (fun w => l.ε w + l.ε (f w)) ≤ (1 - δ/4) * (3 * P.budget) := by
    rw [l.p.expect_add,t]
    nlinarith [l.bill, h.lt]
  obtain ⟨w,m,s,s',c⟩ := l.board.select (l.board.redraw f t) h.pos h.lt
    (fun w => add_nonneg (l.nonneg w) (l.nonneg (f w))) (by linarith) e
  refine ⟨_,_,l.ok w s (l.mem w m) _ ((le_add_of_nonneg_right (l.nonneg _)).trans c),
    l.ok (f w) s' ?_ _ ((le_add_of_nonneg_left (l.nonneg _)).trans c), r w⟩
  intro i
  rw [r, FinLaw.mem_support, hg]
  exact (P.law i).pos (l.mem w m i)

end Lottery

theorem sampling
    (lot : ∀ {A} (P : F.Plan A) (δ : ℝ), P.Valid δ → Nonempty (Lottery P δ)) :
    F.Sampling where
  board P δ h := by
    obtain ⟨l⟩ := lot P δ h
    obtain ⟨d,hd,_⟩ := l.select (G := fun d => Supported d δ) h l.board
    exact ⟨d,hd⟩
  lens P δ h _ _ X D hx := by
    obtain ⟨l⟩ := lot P δ h
    exact l.select h (l.lens X D hx)
  both P δ h g hg := by
    obtain ⟨l⟩ := lot P δ h
    exact l.both h g hg

end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
