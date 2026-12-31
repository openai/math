module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Read
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-! # Rates, and exact prediction by the reading -/
@[expose] public section

noncomputable section

open scoped Classical

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky

variable {A : Amp} {I T : Type}
variable [Fintype I] [Fintype T] {r : Rig A I T} {P : Projection A I T}


lemma exhaust {ι : Type*} [Fintype ι] {X Y : ι → ℝ} (h : ∀ i, X i ≤ Y i)
    (t : ∑ i, Y i ≤ ∑ i, X i) (i) : X i = Y i := by
  by_contra hn
  exact t.not_gt (Finset.sum_lt_sum (fun j _ => h j)
    ⟨i, Finset.mem_univ _, lt_of_le_of_ne (h i) hn⟩)

private theorem super_zero (f : ℝ → ℝ) (hs : ∀ x y, 0 ≤ x → 0 ≤ y → f x + f y ≤ f (x+y))
    (b c : ℝ) (hb : 0 ≤ b) (bd : ∀ x ≥ b, f x ≤ c) : ∀ x, 0 ≤ x → f x ≤ 0 := by
  intro x hx
  by_contra! hp
  have it (n : ℕ) : n * f x + f b ≤ f (b + n*x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, show b + ((n:ℝ)+1)*x = b + n*x + x by ring]
      linarith [hs _ x (show 0 ≤ b + (n:ℝ)*x by positivity) hx]
  obtain ⟨n, hn⟩ := exists_nat_gt ((c - f b)/f x)
  linarith [(div_lt_iff₀ hp).mp hn, it n, bd (b + n*x) (le_add_of_nonneg_right (by positivity))]

private theorem slope (f : ℝ → ℝ) (hn : ∀ x, 0 ≤ f x)
    (hs : ∀ x y, 0 ≤ x → 0 ≤ y → f (x+y) = f x + f y)
    (x) (hx : 0 ≤ x) : x * f 1 ≤ f x := by
  have nat (n : ℕ) : f n = n * f 1 := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      have h := hs 0 0 le_rfl le_rfl
      rw [zero_add] at h
      linarith
    | succ n ih => rw [Nat.cast_succ, hs _ _ (by positivity) zero_le_one, ih]; ring
  apply sub_nonpos.mp
  apply super_zero (fun x => x * f 1 - f x) _ 0 (f 1) le_rfl _ x hx
  · intro x y hx hy
    rw [hs _ _ hx hy]; exact le_of_eq (by ring)
  · intro y hy
    have h := hs _ _ (show 0 ≤ (⌊y⌋₊ : ℝ) by positivity) (sub_nonneg.mpr (Nat.floor_le hy))
    rw [add_sub_cancel, nat] at h
    rw [h]
    linarith [hn (y-⌊y⌋₊), mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one y).le (hn 1)]

lemma Room.pos (U : Room) (x : U.U) : 0 ≤ rk x :=
  U.zero ▸ rk_mono (bot_le (a := x))

namespace Projection

/-- Rate of a fragment. -/
def pace (P : Projection A I T) (o : I → T) (x : I → Level A) : ℝ :=
  rk (P.f 1 o x)

def cost (P : Projection A I T) (H : ℝ) (o : I → T) (x y : I → Level A) :=
  rk (P.f H o x ⊓ P.f H o y) - rk (P.f H o (x ⊓ y))

end Projection

omit [Fintype I] [Fintype T] in
lemma white_mono : Monotone (white : (I → Level A) → Script A I T) :=
  fun _ _ h i _ => h i

lemma Rig.mass_white (r : Rig A I T) (x : I → Level A) :
    r.mass (white x) = r.w * ∑ i, (x i).1 := by
  simp [Rig.mass, white, ← Finset.sum_mul, r.sum_one]

lemma Rig.mass_dot (r : Rig A I T) (i t a) :
    r.mass (dot i t a) = r.w * (r.p t * a.1) := by
  simp [Rig.mass, dot, apply_ite, ite_and]

namespace ReadsArc

variable (h : ReadsArc r P)
include h

lemma rate_sum (x) : ∑ o, P.pace o x = r.w * ∑ i, (x i).1 := by
  simp only [Projection.pace]
  rw [h.splits zero_le_one, h.size zero_le_one, r.mass_white, one_mul]

lemma rate_length {H} (hH : 0 ≤ H) (o x) : rk (P.f H o x) = H * P.pace o x := by
  refine Eq.symm (exhaust (X := fun o => H * P.pace o x)
    (Y := fun o => rk (P.f H o x)) ?_ ?_ o)
  · intro j
    apply slope (fun H => rk (P.f H j x)) (fun _ => Room.pos _ _) _ _ hH
    intro a b ha hb
    refine exhaust (X := fun j => rk (P.f (a+b) j x))
      (Y := fun j => rk (P.f a j x) + rk (P.f b j x)) ?_ ?_ j
    · intro k
      simpa only [Projection.f, inf_eq_left.mpr inf_le_left] using h.layer ha hb k x (white x)
    · have ht := add_nonneg ha hb
      rw [Finset.sum_add_distrib, h.splits ha, h.splits hb, h.splits ht,
        h.size ha, h.size hb, h.size ht, add_mul]
  · rw [← Finset.mul_sum, h.rate_sum, h.splits hH, h.size hH, r.mass_white]

lemma f_mono {H} (hH : 0 ≤ H) (o) : Monotone (P.f H o) :=
  fun _ _ xy => inf_le_inf (h.mono hH (white_mono xy)) le_rfl

lemma rate_mono (o) : Monotone (P.pace o) :=
  fun _ _ xy => rk_mono (h.f_mono zero_le_one o xy)

lemma rate_zero (o) : P.pace o ⊥ = 0 := by
  exact (exhaust (X := fun _ => 0) (Y := fun o => P.pace o ⊥)
    (fun _ => Room.pos _ _) (by simp [h.rate_sum]) o).symm

lemma cost_nonneg {H} (hH : 0 ≤ H) (o x y) : 0 ≤ P.cost H o x y :=
  sub_nonneg.mpr (rk_mono (le_inf (h.f_mono hH o inf_le_left) (h.f_mono hH o inf_le_right)))

/-- Independence length bound. -/
lemma cap {H} (hH : 0 ≤ H) {z : (P.room H).U} {a : (I → T) → _}
    (hz : ∀ o, a o ≤ z) (hframe : ∀ o, a o ≤ P.frame H o) :
    ∑ o, rk (a o) ≤ rk z :=
  le_trans (Finset.sum_le_sum (fun o _ => rk_mono (le_inf (hz o) (hframe o)))) (h.direct hH z)

lemma split_meet {H} (hH : 0 ≤ H) {x y : (P.room H).U}
    {a b : (I → T) → (P.room H).U} (ax : ∀ o, a o ≤ x) (af : ∀ o, a o ≤ P.frame H o)
    (sa : ∑ o, rk (a o) = rk x) (by' : ∀ o, b o ≤ y) (bf : ∀ o, b o ≤ P.frame H o)
    (sb : ∑ o, rk (b o) = rk y) : ∑ o, rk (a o ⊓ b o) = rk (x ⊓ y) := by
  apply le_antisymm (h.cap hH (fun o => inf_le_inf (ax o) (by' o))
    (fun o => inf_le_left.trans (af o)))
  have lo := h.cap hH (a := fun o => a o ⊔ b o)
    (fun o => sup_le_sup (ax o) (by' o)) (fun o => sup_le (af o) (bf o))
  have e := Finset.sum_congr (Eq.refl Finset.univ) (fun o _ => rk_sup_add_rk_inf (a o) (b o))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sa, sb] at e
  linarith [rk_sup_add_rk_inf x y]

lemma cost_sum {H} (hH : r.long ≤ H) (x y) : ∑ o, P.cost H o x y = clash r.γ x y := by
  have hz := r.long_pos.le.trans hH
  unfold Projection.cost
  rw [Finset.sum_sub_distrib, h.splits hz (x ⊓ y), h.split_meet hz _ _ (h.splits hz x)
    _ _ (h.splits hz y), h.cost hH]
  all_goals try intro; first | exact inf_le_left | exact inf_le_right
  ring

lemma cost_le {H} (hH : r.long ≤ H) (o x y) : P.cost H o x y ≤ clash r.γ x y := by
  rw [← h.cost_sum hH]
  exact Finset.single_le_sum (f := fun o => P.cost H o x y)
    (fun _ _ => h.cost_nonneg (r.long_pos.le.trans hH) _ _ _) (Finset.mem_univ o)

lemma rate_val (o x y) :
    P.pace o (x ⊔ y) + P.pace o (x ⊓ y) = P.pace o x + P.pace o y := by
  refine Eq.symm (exhaust (X := fun o => P.pace o x + P.pace o y)
    (Y := fun o => P.pace o (x ⊔ y) + P.pace o (x ⊓ y)) ?_ ?_ o)
  · intro j
    let d := P.pace j x + P.pace j y - (P.pace j (x ⊔ y) + P.pace j (x ⊓ y))
    suffices 1 * d ≤ 0 by simpa [d] using this
    apply super_zero (fun H => H * d) (by intros; rw [add_mul]) r.long (clash r.γ x y)
      r.long_pos.le _ 1 zero_le_one
    intro H Hl
    have hz := r.long_pos.le.trans Hl
    let X := P.f H j x
    let Y := P.f H j y
    have m := h.f_mono hz j
    have le : X ⊔ Y ≤ P.f H j (x ⊔ y) := sup_le (m le_sup_left) (m le_sup_right)
    apply le_trans _ (h.cost_le Hl j x y)
    simp only [d, mul_sub, mul_add, ← h.rate_length hz, Projection.cost]
    linarith [rk_sup_add_rk_inf X Y, rk_mono le]
  · simp only [Finset.sum_add_distrib, h.rate_sum, ← mul_add]
    simp only [← Finset.sum_add_distrib]
    exact le_of_eq (congrArg (r.w * ·) (Finset.sum_congr rfl
      (fun i _ => max_add_min (x i).1 (y i).1)))

lemma promote {x y} {o X} (hx : ∀ H, 0 ≤ H → P.f H o x ≤ P.s H X)
    (hy : ∀ H, 0 ≤ H → P.f H o y ≤ P.s H X) :
    ∀ H, 0 ≤ H → P.f H o (x ⊔ y) ≤ P.s H X := by
  intro H hH
  apply gap_nonpos.mp
  apply super_zero (fun H => gap (P.f H o (x ⊔ y)) (P.s H X)) _
    r.long (clash r.γ x y) r.long_pos.le _ H hH
  · intro a b ha hb
    unfold gap
    rw [h.rate_length ha, h.rate_length hb, h.rate_length (add_nonneg ha hb), add_mul]
    linarith [h.layer ha hb o (x ⊔ y) X]
  · intro a hl
    have ha := r.long_pos.le.trans hl
    refine (gap_anti_right (sup_le (hx a ha) (hy a ha)) _).trans (le_trans ?_ (h.cost_le hl o x y))
    have hm := h.f_mono ha o
    rw [gap, inf_eq_right.mpr (sup_le (hm le_sup_left) (hm le_sup_right))]
    have he := congrArg (a * ·) (h.rate_val o x y)
    simp only [mul_add, ← h.rate_length ha] at he
    unfold Projection.cost
    linarith [rk_sup_add_rk_inf (P.f a o x) (P.f a o y)]

lemma predict (X : Script A I T) (o) :
    ∀ H, 0 ≤ H → P.f H o (hue X o) ≤ P.s H X := by
  let z (S : Finset I) (i) := if i ∈ S then X i (o i) else ⊥
  rw [show hue X o = z Finset.univ by ext; simp [hue, z]]
  suffices ∀ S H, 0 ≤ H → P.f H o (z S) ≤ P.s H X by exact this _
  intro S
  induction S using Finset.induction with
  | empty =>
    rw [show z ∅ = ⊥ by ext; simp [z]]
    intro H hH
    exact inf_le_left.trans (h.mono hH (fun _ _ => bot_le))
  | @insert i S hi ih =>
    rw [show z (insert i S) = ping i (X i (o i)) ⊔ z S by
      funext j; by_cases e : j = i <;> simp [e, z, hi, ping]]
    refine h.promote ?_ ih
    intro H hH
    refine (h.part hH o i _).trans (h.mono hH ?_)
    intro j t
    unfold dot
    split
    · rename_i e; rcases e with ⟨rfl,rfl⟩; exact le_rfl
    exact bot_le

lemma ping_part (i : I) (a : Level A) (t : T) :
    ∑ o, (if o i = t then P.pace o (ping i a) else 0) = r.w * (r.p t * a.1) := by
  refine exhaust (X := fun t => ∑ o, if o i = t then P.pace o (ping i a) else 0)
    (Y := fun t => r.w * (r.p t * a.1)) ?_ ?_ t
  · intro s
    have he := h.direct zero_le_one (P.s 1 (dot i s a))
    rw [h.size zero_le_one, r.mass_dot, one_mul] at he
    refine le_trans (Finset.sum_le_sum (fun o _ => ?_)) he
    split
    · rename_i eq; subst s
      exact rk_mono (le_inf (h.part zero_le_one o i a) inf_le_right)
    exact Room.pos _ _
  · rw [← Finset.mul_sum, ← Finset.sum_mul, r.sum_one, Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, h.rate_sum]
    simp [ping, apply_ite]

lemma rate_ping (o) (x : I → Level A) :
    P.pace o x = ∑ i, P.pace o (ping i (x i)) := by
  let z (S : Finset I) (i) := if i ∈ S then x i else ⊥
  suffices ∀ S, P.pace o (z S) = ∑ i ∈ S, P.pace o (ping i (x i)) by
    simpa [z] using this Finset.univ
  intro S
  induction S using Finset.induction with
  | empty =>
    rw [show z ∅ = ⊥ by ext; simp [z]]
    simp [h.rate_zero]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, ← ih, ← h.rate_val,
      show z (insert i S) = ping i (x i) ⊔ z S by
        funext j; by_cases e : j = i <;> simp [e, z, hi, ping],
      show ping i (x i) ⊓ z S = ⊥ by
        funext j; by_cases e : j = i <;> simp [e, z, hi, ping],
      h.rate_zero, add_zero]

lemma size_predict {H} (hH : 0 ≤ H) (X : Script A I T) :
    ∑ o, rk (P.f H o (hue X o)) = rk (P.s H X) := by
  have rates : ∑ o, P.pace o (hue X o) = r.mass X := by
    rw [Finset.sum_congr (Eq.refl Finset.univ) (fun o _ => h.rate_ping o _), Finset.sum_comm,
      Rig.mass, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, Finset.sum_congr (Eq.refl Finset.univ)
      (fun t _ => (h.ping_part i (X i t) t).symm)]
    symm
    rw [Finset.sum_comm]
    simp [hue]
  simp only [h.rate_length hH, h.size hH, ← Finset.mul_sum, rates]

lemma actual_contact {H} (hH : 0 ≤ H) (X Y) :
    rk (P.s H X ⊓ P.s H Y) - H * r.mass (X ⊓ Y) =
      ∑ o, P.cost H o (hue X o) (hue Y o) := by
  rw [← h.split_meet hH (fun o => h.predict X o H hH) (fun _ => inf_le_right)
      (h.size_predict hH X) (fun o => h.predict Y o H hH) (fun _ => inf_le_right)
      (h.size_predict hH Y),
    ← h.size hH (X ⊓ Y), ← h.size_predict hH, ← Finset.sum_sub_distrib]
  rfl

end ReadsArc

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
