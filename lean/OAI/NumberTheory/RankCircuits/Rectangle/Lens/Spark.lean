/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Columns
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Wake

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {a b : Mode}
variable (hp : z.Has p) (hs : z.Live s)
variable (ha : z.Valid a) (hb : z.Valid b)

include hp hs ha

lemma tiny_power {e : ℕˢ} (l : z.fare p e =ₐ[z.G.v] 0) :
    (z.rowPower s p a e).range = ⊤ := by
  have ml : z.load e =ₐ[z.G.v] 0 := by rw [z.fare_eq] at l; trop
  have g : z.stroke 4 ◃ z.berth (p := p) s a ≤ z.ballast e ◃ z.berth s a :=
    (z.stroke_anti (show (1:ℕˢ) ≤ 4 by norm_num) _).trans
      (z.stroke_one_ballast hp hs a (by trop))
  have m := z.model_hull hp hs ha
  have d := m.leak m.marks_top m.le le_rfl (z.marks_power hp hs ha e)
    (by rw [wake_eq]; exact le_sup_left)
  rw [wake,sup_of_le_right g,bowtop,Wind.vol,← z.debt_eq (z.ballast_le_nat ..)] at d
  have := d.trans (z.debt_ballast hp hs (by trop) a)
  exact top_unique (HX.Obj.Sub.leak_eq_zero.mp (by rw [← div_left_inj' z.unit_pos.ne',zero_div]; rtrop))

lemma rowPower_add (e f) : z.rowPower s p a (e+f) =
    (z.rowPower s p a e).comp (z.rowPower s p a f) := by
  refine (z.cruise_power hp hs ha _).eq
    ((z.cruise_power hp hs ha _).comp (z.cruise_power hp hs ha _)) ?_
  rw [← Wind.pen_mul,← ballast_add,
    show ((e+f : ℕˢ) : ℤˢ) = e + f by standardize; simp]

lemma rowPower_anti {e f : ℕˢ} (l : z.fare p e ≤ₐ[z.G.v] z.fare p f) :
    (z.rowPower s p a f).range ≤ (z.rowPower s p a e).range := by
  rcases le_total e f with g|g
  · exact (z.marks_power hp hs ha _).le (z.marks_power hp hs ha _)
      (z.wake_le (z.ballast_anti (by standardize with g; exact_mod_cast g) _))
  obtain ⟨d,rfl⟩ : ∃ d, e = f + d := by standardize with g; exact Nat.exists_eq_add_of_le g
  rw [z.fare_add_nat] at l
  have k := z.tiny_power hp hs ha (e := d) (by trop [z.fare_nonneg p d])
  rw [z.rowPower_add hp hs ha]
  unfold Hom.range at *
  rw [Hom.image_comp,k]

end Boat
end OAI.NumberTheory.RankCircuits.Square
