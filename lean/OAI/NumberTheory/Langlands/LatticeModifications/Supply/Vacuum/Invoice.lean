module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Tax

/-!
# Bill bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


def price (A : Tokens) (p : Ticket) (s : ℕ) : ℝ :=
  (snow A).card * (1+bonus p s)

variable {T : Tray} {F : Face} {s : ℕ} {p : Ticket} {A : Tokens}

structure Capped (T : Tray) (s : ℕ) (p : Ticket) (A : Tokens) : Prop
    extends Bill T s A where
  cap : Cap T s p A
  ticket : p ∈ T

namespace Capped
variable (a : Capped T s p A) (c : Calendar T F)
include a c

lemma count : (snow A).card ≤ (sheet p s).nDust :=
  card_le_card (fun _ m => c.history (a.issue_mem c m) (n_le (a.cap _ m))
    (c.names.listed (a.valid (snow_sub _ m))).2.mem)

lemma width : UpTo (2*(sheet p s).nDust) (T.base A) := by
  intro x; rw [a.base_tax c]
  apply le_trans (sum_le_sum fun t _ => tax_le (issue T t) s x)
  simpa [mul_comm] using mul_le_mul_of_nonneg_left
    (Nat.cast_le (α:=ℝ) |>.mpr (a.count c)) (show 0 ≤ (2:ℝ) by norm_num)

lemma page {t} (h : t ∈ snow A) : page (issue T t) s ⊆ page p s :=
  c.page_le (a.issue_mem c h) a.ticket (a.cap _ h)

lemma face : (T.base A).face ⊆ Vacuum.page p s := by
  apply face_sub; intro x n; rw [a.base_tax c]
  exact sum_eq_zero fun _ m => ite_eq_right (fun h => n (a.page c m h))


lemma grain {Y} (y : Y ∈ T.dust A) : Y.face ⊆ Vacuum.page p s ∧ UpTo 1 Y := by
  obtain ⟨t,h,g⟩ := dust_pick y
  have e := a.bite_width c h g
  rw [ray_face e (bite_pos ..)]
  exact ⟨a.page c h,fun x => by rw [e]; exact ray_le (bite_le ..) zero_le_one x⟩

lemma old (m : s ∈ F.slots) (e : Early T s p A) :
    (T.dust A).card ≤ (sheet p s).old := by
  rw [a.dust_batch c]
  apply le_trans (sum_le_sum fun _ h => c.batch_lt (a.issue_mem c h) a.ticket m (e _ h))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (a.count c)

end Capped

lemma Peel.one_le (h : Peel T s p A) : 1 ≤ ((snow A).card : ℝ) := by
  obtain ⟨_,m,_⟩ := h.has
  exact_mod_cast card_pos.mpr ⟨_,m⟩

lemma Peel.price_pos (h : Peel T s p A) : 0 < price A p s :=
  mul_pos (one_pos.trans_le h.one_le) (add_pos one_pos (bonus_pos ..))

structure Invoice (T : Tray) (s : ℕ) (p : Ticket) (A : Tokens) : Prop
    extends Bill T s A, Peel T s p A

namespace Invoice
variable (a : Invoice T s p A) (c : Calendar T F)
include a c

lemma ticket : p ∈ T := by obtain ⟨_,h,rfl⟩ := a.has; exact a.issue_mem c h

lemma capped : Capped T s p A := ⟨a.toBill,a.cap,a.ticket c⟩


lemma swap {t} (h : t ∈ snow A) : page (issue T t) s = page p s ∧
    batch (issue T t) s = batch p s ∧ bonus (issue T t) s = bonus p s ∧
    bite (issue T t) s = bite p s :=
  let e := c.page_eq (a.issue_mem c h) (a.ticket c) (a.eq _ h)
  ⟨e.1,price_eq e.1 e.2⟩

lemma base : width (T.base A) = ray (page p s) (price A p s) := by
  funext x
  rw [a.base_tax c,sum_congr rfl (g := fun _ => tax p s x)]
  · by_cases h : x ∈ page p s <;> simp [tax,ray,h,price,mul_add]
  · intro _ h
    simp only [tax,(a.swap c h).1,(a.swap c h).2.2.1]

lemma dust {Y} (y : Y ∈ T.dust A) : width Y = ray (page p s) (bite p s) := by
  obtain ⟨_,h,g⟩ := dust_pick y
  rw [a.bite_width c h g,(a.swap c h).1,(a.swap c h).2.2.2]

lemma card : (T.dust A).card = (snow A).card * batch p s := by
  rw [a.dust_batch c,sum_congr rfl (g:=fun _ => batch p s) (fun _ h => (a.swap c h).2.1),
    sum_const,smul_eq_mul]

lemma difference : price A p s - (T.dust A).card * bite p s = (snow A).card * bonus p s := by
  rw [price,a.card c,Nat.cast_mul,mul_assoc,batch_bite]; ring

lemma lower : bonus p s ≤ price A p s - (T.dust A).card * bite p s := by
  rw [a.difference c]
  exact le_mul_of_one_le_left (bonus_pos p s).le a.one_le

lemma upper : price A p s - (T.dust A).card * bite p s ≤ (sheet p s).nDust * bonus p s := by
  rw [a.difference c]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((a.capped c).count c)) (bonus_pos p s).le

lemma price_le : price A p s ≤ 2*(sheet p s).nDust := by
  rw [mul_comm]
  exact mul_le_mul (Nat.cast_le.mpr ((a.capped c).count c)) (by linarith [bonus_le p s])
    (add_pos one_pos (bonus_pos ..)).le (by positivity)

lemma fee (m : s ∈ F.slots) :
    (T.shelf F).Fee s (page p s) (T.cell A) (price A p s) (bite p s) := by
  have f := c.names.fits a.valid
  have u := c.page_slots (a.ticket c) m
  refine ⟨⟨f.sub,m,?_⟩,u,a.base c,?_,?_,fun _ => a.dust c,fun _ y => dust_lags y,
    fun _ => f.apart, fun _ y _ z => dust_pairs y z,bite_pos ..,
    sub_pos.mp ((bonus_pos p s).trans_le (a.lower c))⟩
  · rw [←slots_face]
    change (T.base A).face.slots = _
    rw [ray_face (a.base c) a.price_pos]
    exact u

  · apply card_pos.mp
    change 0 < (T.dust A).card
    rw [a.card c]
    exact Nat.mul_pos (by exact_mod_cast one_pos.trans_le a.one_le) (batch_pos ..)
  · intro Y y
    exact ⟨mem_powerset.mp (f.grains y),m,
      by rw [←slots_face,ray_face (a.dust c y) (bite_pos ..)]; exact u⟩

end Invoice

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
