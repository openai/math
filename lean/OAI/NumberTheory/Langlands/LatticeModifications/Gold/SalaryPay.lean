module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Salary
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.SplitPay
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Bonus

/-! # Cartesian peak costs and unary salary shares -/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open PIT Supply Custodian Clerk Ministry
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
  {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}
  {Q : Floor r h e}
  {Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]
  {price : (s.Pair → ℝ) → Λ} {b : Client M} {m : ℝ}

open Slots Salary

structure Bullion (Q : Floor r h e) : Prop where
  paid : Q.Paid
  bonus : Q.Bonus
  yew : Bay.YewLaw r Q.D Q.Z

namespace Salary

variable (w : Salary Q b m price)
include w

lemma check {f} (hf : SmallFee f) :
    Tendsto (fun i ↦ m * Q.Z.cost Q.D.epoch b.A f i) r.U.f (𝓝 ((salary Ω price).cost f)) := by
  have t := w.quotes.eligible hf
  rw [gap_eq, sup_eq_left.mpr (w.quotes.le hf)] at t
  rw [Duty.cost,w.paid .zero,w.paid hf]
  exact t

lemma cost_add {f} (hf : Flat f) (c : ℝ) :
    (salary Ω price).cost (fun z ↦ f z + c) =
    (salary Ω price).cost f + BT.mass Λ * c := by
  rw [Duty.cost, Duty.cost, w.law.add hf, rk_shift]
  ring

variable [PrintingKit] (k : Bullion Q) (z : PlainPage r b.A)
include k z

lemma cartesian {f g : s.q.Pair → ℝ} (hf : SmallFee f) (hg : SmallFee g) :
    (salary Ω price).cost (fun z ↦ f z.1 + g z.2) =
    (salary Ω price).cost (fun z ↦ f z.1) + (salary Ω price).cost (fun z ↦ g z.2) := by
  have a := hf.comp (Q.rawBook false).l
  have b := hg.comp (Q.rawBook false).r
  apply tendsto_nhds_unique (w.check (a.add b)) (((w.check a).add (w.check b)).congr' _)
  filter_upwards [split_add (k.bonus.print false) z hf hg] with t h
  rw [← mul_add]
  exact congrArg (m * ·) h.symm

lemma pair : (salary Ω price).Pair Prod.fst Prod.snd where
  toLaw := w.law
  wood := w.wood k.yew false
  cartesian {f g} hf hg := by
    obtain ⟨c,hc⟩ := hf.affordable.exists
    obtain ⟨d,hd⟩ := hg.affordable.exists
    have e := w.cartesian k z hc hd
    have a := hf.comp (Prod.fst (β := s.q.Pair))
    have b := hg.comp (Prod.snd (α := s.q.Pair))
    rw [show (fun z : s.Pair ↦ f z.1 + c + (g z.2 + d)) =
        (fun z ↦ f z.1 + g z.2 + (c+d)) by ext; ring,
      w.cost_add (a.add b), w.cost_add a, w.cost_add b] at e
    unfold Function.comp
    linear_combination e

end Salary

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
