module

public import OAI.NumberTheory.Langlands.PressureBook

/-!
# Playing an entire track of fees
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


variable {α : Type*} [Lattice α] [Ranked α] [Lowers α] [OrderBot α]

structure Track (x : ℝ → α) : Prop where
  silence {p} : p ≤ 0 → x p = ⊥
  slide (p) {t : ℝ} : 0 ≤ t → lower t (x p) = x (p - t)

variable {x : ℝ → α}

lemma Track.mono (hx : Track x) : Monotone x := by
  intro a b h
  have e := hx.slide b (sub_nonneg.mpr h)
  rw [sub_sub_cancel] at e
  rw [← e]
  exact lower_le ..

lemma Track.down (hx : Track x) (p : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    lower t (x (p+t)) = x p := by
  rw [hx.slide _ ht, add_sub_cancel_right]

lemma Track.trim (hx : Track x) {p t : ℝ} (ht : 0 ≤ t) (hp : p ≤ t) :
    lower t (x p) = ⊥ := by
  rw [hx.slide _ ht, hx.silence (sub_nonpos.mpr hp)]

lemma Track.le (hx : Track x) {p : ℝ} {a} (h : ∀ t : ℝ, 0 < t → x (p-t) ≤ a) :
    x p ≤ a := by
  refine le_of_lower_le (hx.down p zero_le_one).symm.le zero_lt_one fun t ht => ?_
  rw [hx.slide _ ht.le]
  exact h t ht

lemma track_sup {y} (hx : Track x) (hy : Track y) : Track (fun p => x p ⊔ y p) where
  silence hp := by rw [hx.silence hp, hy.silence hp, sup_idem]
  slide p _ ht := by rw [lower_sup, hx.slide _ ht, hy.slide _ ht]

lemma Surface.track {S : Type*} (P : Surface S α) {D : Set S}
    (h : ∀ p, P.Forms (x p) D (fun _ => p)) : Track x where
  silence hp := (h _).eq (P.forms_free fun _ _ => hp)
  slide p _ ht := ((h p).lower ht).eq (h _)

end OAI.NumberTheory.Langlands.LatticeModifications
