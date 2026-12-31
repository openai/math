module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Glitter
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Wage
public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Yew
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor

/-! # Peak salary at an Era quote -/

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

def salary (Ω : Worth.Mask S) (price : (s.Pair → ℝ) → Λ) : Duty s.Pair (Worth.Mask S) Λ where
  pay := wage price
  fits := fit s Ω

abbrev vendor (Q : Floor r h e) : Clerk.Desk r.U h s.Pair :=
  ⟨Q.D.epoch,Q.b,Q.Z,Q.W⟩

structure Salary (Q : Floor r h e) (b : Client M) (m : ℝ) (price : (s.Pair → ℝ) → Λ) :
    Prop where
  quotes : (vendor Q).Quotes b m price
  ok : ∀ᶠ i in r.U.f, Worth.ok r Q.D i (b.A i).pay

namespace Salary
open Bay
variable (w : Salary Q b m price)
include w
lemma paid {f} (hf : SmallFee f) : (salary Ω price).pay f = price f :=
  Wage.paid w.quotes hf

lemma law : (salary Ω price).Law where
  anti hf hg h := Wage.anti w.quotes hf hg h
  add := Wage.shiftPay w.quotes
  high := Wage.high w.quotes

lemma clipped {f g : s.Pair → ℝ} (hf : SmallFee f) (hg : SmallFee g)
    (h : ∀ᶠ i in r.U.f, ∀ α, Worth.ok r Q.D i α →
      (Worth.reg Q.D Q.Z i α).gain f (f ⊔ g) = 0) :
    price f ≤ price g := by
  apply w.quotes.shared_le hf hg
  filter_upwards [w.ok,h] with i ok h
  exact (h _ ok).le

omit w in
def pick (s : Spire l) (d : Bool) (x : s.Pair) : s.q.Pair :=
  if d then x.2 else x.1

omit w in
lemma yew_small {f : s.q.Pair → ℝ} (d) (hf : SmallFee f) (a) (t : ℝ) {k} (hk : 0 ≤ k) :
    SmallFee (yew s d a f t k) := by
  have h := flat (hf.comp (pick s d))
  unfold yew
  apply ((h.pick (Flat.const 0) _).add (Flat.const k)).small
  · intro x; rw [Pi.zero_apply]; apply add_nonneg _ hk; split
    · exact hf.nonneg _
    · exact le_rfl
  · intro x; split
    · exact Or.inl rfl
    · exact Or.inr rfl

lemma yew_chord (y : YewLaw r Q.D Q.Z) {f : s.q.Pair → ℝ} (d)
    (hf : SmallFee f) (a) (B : ℝ) :
    Chord (fun t ↦ wage price (yew s d a f t B)) := by
  intro t T u ht hT hu x r v e e'
  let p := yew s d a f
  let C := max r v - B
  have k : 0 ≤ B + C - r := by dsimp [C]; linarith [le_max_left r v]
  have K : 0 ≤ B + C - v := by dsimp [C]; linarith [le_max_right r v]
  have k' : 0 ≤ B + C - ((1-u)*r+u*v) := by
    nlinarith [mul_nonneg hu.1 K, mul_nonneg (sub_nonneg.mpr hu.2) k]
  have eq t r (k : 0 ≤ B + C - r) :
      shift (wage price (p t B)) r = shift (price (p t (B+C-r))) C := by
    have e : (fun x ↦ p t B x + (C-r)) = p t (B+C-r) := by ext; unfold p yew; ring
    have h : SmallFee (fun x ↦ p t B x + (C-r)) := e ▸ yew_small d hf a t k
    rw [Wage.pay w.quotes h, e, shift_shift, sub_add_cancel]
  rw [eq _ _ k] at e
  rw [eq _ _ K] at e'
  rw [eq _ _ k']
  have h1 := yew_small d hf a t k
  have h2 := yew_small d hf a T K
  apply (le_inf e e').trans
  rw [← shift_inf, ← w.quotes.both h1 h2]
  apply shift_mono (w.clipped (h1.sup h2) (yew_small d hf a _ k') _) le_rfl
  rw [show B+C-((1-u)*r+u*v) = (1-u)*(B+C-r)+u*(B+C-v) by ring]
  exact y d a f hf ht hT k K hu

lemma wood (y : YewLaw r Q.D Q.Z) (d) : (salary Ω price).Wood (pick s d) := by
  classical
  intro Z c
  filter_upwards [eventually_le_atBot 0] with B hB
  let g x := if x ∈ Z then -B else 0
  have hg : SmallFee g := by
    apply ((Flat.const (-B)).pick (Flat.const 0) (fun _ ↦ by unfold g; split <;> simp)).small
    intro x
    exact ite_nonneg (neg_nonneg.mpr hB) le_rfl
  convert w.yew_chord y d hg (Ω ⊓ c) B using 1
  ext t
  unfold Duty.box Duty.base
  change wage _ _ = _
  congr 1
  ext x
  unfold Duty.zone yew g
  simp only [salary, fit, mem_inter_iff, mem_preimage, mem_ofPred_eq, pick]
  generalize (if d then x.2 else x.1) = z
  by_cases h : z ∈ Z <;> simp [h]
  split <;> simp

end Salary

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
