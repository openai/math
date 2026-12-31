module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Fixture

/-!
# Balance of bank marker width
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


namespace Fixture

lemma bank_width (b : Bank) (c) :
    b.union.pay.width c = b.n * b.template.word.pay.width c := by
  rw [Tokens.pay_width,Bank.union,sum_biUnion (fun i _ k _ h => b.disjoint h)]
  have e (i) : (b.word i).pay.width c = b.template.word.pay.width c := by
    rcases c with ⟨s,t⟩
    rw [Bank.word,Marker.pay_width,Marker.pay_width]
    rfl
  simp_rw [← Tokens.pay_width,e]
  simp

variable {T : Tray} {F : Face} {j : Job} {b : Bank}
    {A C : Tokens} {m : Marker}
    (g : Fixture T F j b A C m)
include g

lemma poise (i : Fin b.n) :
    Balanced (T.base (badgeCore m b \ b.word i)) := by
  let Y := badgeCore m b \ b.word i
  have t := g.core.right i
  rw [(g.core.rp i).base]
  let x : ℝ := thin m.addr.n
  let y : ℝ := (b.n-1 : ℝ) * thin b.template.addr.n
  have xpos : 0 < x := Rat.cast_pos.mpr (thin_pos _)
  have ypos : 0 ≤ y := mul_nonneg
    (sub_nonneg.mpr (by exact_mod_cast g.npos))
    (Rat.cast_pos.mpr (thin_pos _)).le

  have e (c) : Y.pay.width c =
      m.word.pay.width c + (b.n-1 : ℚ) * b.template.word.pay.width c := by
    have d := spread (show Disjoint (badgeCore m b \ b.word i) (b.word i) from sdiff_disjoint)
    rw [sdiff_union_of_subset (g.core.word_sub i)] at d
    change _ = Y.pay.width + _ at d
    rw [badgeCore,spread g.faster] at d
    have d := congrFun d c
    have f : (b.word i).pay.width c = b.template.word.pay.width c := by
      rcases c with ⟨s,k⟩
      rw [Bank.word,Marker.pay_width,Marker.pay_width]
      rfl
    rw [Pi.add_apply,Pi.add_apply,bank_width,f] at d
    linarith

  have w (s k) : Vacuum.width Y.pay (s,k) =
      (if s ∈ m.slots ∧ m.name s = k then x else 0) +
      (if s ∈ m.slots ∧ b.template.name s = k then y else 0) := by
    simp only [Vacuum.width,e,Marker.pay_width,g.fits.1,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,
      Rat.cast_one,Rat.cast_natCast]
    split_ifs <;> simp [x,y]
  refine ⟨x+y, by linarith, ?_, ?_⟩
  · rintro ⟨s,k⟩
    rw [w]
    split_ifs <;> linarith
  · rw [Fat,t.pay_slots]
    intro s ms
    rcases le_total y x with h | h
    · refine ⟨m.name s,?_⟩
      rw [w,ite_eq_left ⟨ms,rfl⟩]; split <;> linarith
    · refine ⟨b.template.name s,?_⟩
      rw [w,ite_eq_left (show _ ∧ b.template.name s = _ from ⟨ms,rfl⟩)]; split <;> linarith

end Fixture


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
