module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.SalaryPay
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Majesty
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Stage

/-! # Salary cost of a live stamp -/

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

open Slots Pillar

section period
variable {σ : Type} {O : Orchard σ} {q : Custodian.Period r h O} (g : q.Good)
  {A : I → Tokens} {x : Qty} {f : O.Fee}

include g
lemma valid_small (hf : O.Valid f) : SmallFee f := by
  obtain ⟨c,_,hc⟩ := g.sound.bounded hf.mem
  exact ⟨hf.nonneg g.debit,max 0 c,le_max_left ..,fun s ↦ (hc s).trans (le_max_right ..)⟩

lemma one_live (hx : r.F.White x) : O.Live (q.paint (r.here x)) 1 := by
  have w := g.extensive hx le_rfl
  refine ⟨w,⟨g.sound.const_mem 1, fun _ _ ↦ zero_le_one⟩, ?_⟩
  convert g.sound.weak_shift (g.free w) 1
  ext
  exact (zero_add _).symm

lemma live_income [PeriodKit] [PrintingKit]
    (a : PlainPage r A) (hx : HasWidth r.U r.F A x)
    (hf : O.Live (q.paint (r.here x)) f) :
    Tendsto (q.booklet.cost q.D.epoch A f) r.U.f (𝓝 (O.pay (q.paint (r.here x)) f)) := by
  have H := PIT.Station.attained_of_approaches (s := r) hx
  have b : Period.Steady r A := ⟨a, by rw [H.temper_eq]; exact H⟩
  have e : q.z A = q.paint (r.here x) := congrArg q.paint H.temper_eq
  have s := valid_small g hf.valid
  rw [← e] at hf ⊢
  have p := (PeriodKit.sound g).cost b hf
  have u := g.imprint.uses g.printing a
  have diff := u.top.gap (u.panel s) u
  rw [← sub_zero (O.pay ..)]
  apply (Tendsto.sub p diff).congr'
  filter_upwards [weight u] with i hi
  dsimp only [Booklet.penalty]
  rw [hi.2, sup_eq_right.mpr s.nonneg, sub_zero]
  exact sub_sub_cancel _ _

omit g in
lemma hasWidth_slots (hx : HasWidth r.U r.F A x) (T) :
    HasWidth r.U (r.F.onSlots T) (words A T) (x.onSlots T) where
  supports := Slots.supports hx.supports T
  current := hx.current.mono fun i h ↦ by
    unfold words; rw [width]; exact Slots.supports h T
  le := hx.le.mono fun i h ↦ by
    unfold words; rw [width]; exact Slots.mono h T
  tendsto := by
    simp only [words,width]
    apply tendsto_pi_nhds.mpr
    intro c
    unfold Qty.onSlots
    split
    · exact tendsto_pi_nhds.mp hx.tendsto c
    · exact tendsto_const_nhds

end period

lemma Salary.lustrous [PeriodKit] [PrintingKit]
    (w : Salary Q b m price) (k : Bullion Q)
    {x : Qty} (hx : r.F.White x) (z : PlainPage r b.A) (hx' : Precise r x b) :
    Lustrous e.P Ω (twine Q x) (salary Ω price) where
  fits := rfl
  pair := w.pair k z
  pays d := by
    let c d := (Q.uni d).cost Q.D.epoch (words b.A {s.slot d})
    let pay d := e.P.O.pay (twine Q x d)
    have earned d {f} (hf : e.P.O.Live (twine Q x d) f) :
        Tendsto (c d f) r.U.f (𝓝 (pay d f)) :=
      live_income (k.paid.good d) (z.onSlots _) (hasWidth_slots hx' _) hf
    refine ⟨m * pay (!d) 1, fun f hf ↦ ?_⟩
    have sm := valid_small (k.paid.good d) hf.valid
    have stamp : SmallFee (Stamp s d e.P f) := sm.comp (fun x ↦ _)
    rw [mul_assoc]
    apply tendsto_nhds_unique (w.check stamp)
    apply (((earned (!d) (one_live (k.paid.good _) (white hx _))).mul
      (earned d hf)).const_mul m).congr'
    cases d
    · filter_upwards [split_west (k.paid.print false) z sm] with i h
      exact congrArg (m * ·) h.symm
    · filter_upwards [split_east (k.paid.print false) z sm] with i h
      exact congrArg (m * ·) h.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
