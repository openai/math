module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Wick

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Voicing

/-!
# Caps for a voicing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Ballot

open Depths
open scoped Ac
set_option autoImplicit false

universe u
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]

open Crystal.Singer
open scoped Classical

variable {ι κ μ : Type} [DecidableEq ι]
    {X : C} {h : ℝ} {A : Finset ι} {u : (ι → ℝ) → ℝ} {p : ι → Pitch}
    {T : (ι → ℝ) → (ι → ℝ) → Sb X}

variable (H : Ballot h A u p T)
  (e : κ ↪ ι) (t f : ι → ℝ) {b : Box κ}

include H

omit [LocalCore C] in
lemma voiceCap (hb : b.Valid) :
    b.cap (T t ∘ voice e f) ≤ u t * ∏ i ∈ A, (voiceBox e f hb).charge p i := by
  let z := b.posts (T t ∘ voice e f)
  refine H.cost t (voiceBox e f hb) z (fun i _ hi => ?_)
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
  rw [voiceBox_step]
  exact Finset.le_sup (f := fun k => T t (voice e f (b.call k))) hk

variable [Fintype κ]

omit [LocalCore C] in
lemma voiceBill (hb : b.Valid) (tu : 0 ≤ u t) (ea : ∀ k, e k ∈ A) :
    b.cap (T t ∘ voice e f) ≤ u t * b.bill (p ∘ e) :=
  (H.voiceCap e t f hb).trans
    (mul_le_mul_of_nonneg_left (voiceBox_bill e f hb p ea) tu)

omit [LocalCore C] in
lemma voiceSpare [Fintype μ] (hb : b.Valid) (tu : 0 ≤ u t) (ea : ∀ k, e k ∈ A)
    {r : μ ↪ ι} (ra : ∀ j, r j ∈ A) (d : Spare e r) :
    b.cap (T t ∘ voice e f) ≤
      u t * ((∏ j, (p (r j)).atGap (f (r j))) * b.bill (p ∘ e)) :=
  (H.voiceCap e t f hb).trans
    (mul_le_mul_of_nonneg_left (voiceBox_spare e f hb p ea ra d) tu)

lemma price_voice (tu : 0 ≤ u t) (ea : ∀ k, e k ∈ A) (x) :
    crown (T t (voice e f x)) ≤ u t * ∏ k, (p (e k)).atGap (x k) := by
  let w : Trips ι := ⟨∅, voice e f x, voice e f x, fun _ _ => le_rfl⟩
  refine (H.price t _).trans (mul_le_mul_of_nonneg_left ?_ tu)
  have s : Finset.univ.map e ⊆ A := by
    intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hi
    exact ea k
  simpa [Trips.charge, w] using w.reserve p s

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Ballot

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass


open Depths
open scoped Ac
set_option autoImplicit false

universe u
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]

open Crystal.Singer

variable {X : C}

lemma drop_bot (z : Sb X) : drop ⊥ z = 0 := by
  rw [drop, Mor.push_bot, rate_bot]

omit [Measured C] [LocalCore C] [TauDepth C] in
lemma push_sum {L : Type*} {Y : C} (f : Mor X Y) (s : Finset L) (x : L → Sb X) :
    f.push (s.sup x) = s.sup fun l => f.push (x l) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact f.push_bot
  | insert _ _ _ ih => simp only [Finset.sup_insert, Mor.push_sup, ih]

lemma drop_sum {L : Type*} (s : Finset L) (x : L → Sb X) (z) :
    drop (s.sup x) z ≤ ∑ l ∈ s, drop (x l) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [drop_bot]
  | @insert l s h ih =>
    rw [Finset.sum_insert h, Finset.sup_insert, drop, Mor.push_sup]
    exact (rate_sup ..).trans (add_le_add le_rfl ih)

/-- Labels may bill different score cells. -/
lemma drop_sum_cap {L : Type*} {κ : Type} (s : Finset L) (b : L → Box κ)
    (x : L → (κ → ℝ) → Sb X) (t : ℝ) (z)
    (hit : ∀ l ∈ s, ∀ k ∈ (b l).across, dunk t (x l ((b l).call k)) ≤ z) :
    drop (dunk t (s.sup fun l => x l (b l).lo)) z ≤ ∑ l ∈ s, (b l).cap (x l) := by
  rw [dunk, push_sum]
  refine (drop_sum ..).trans (Finset.sum_le_sum fun l hl => ?_)
  refine drop_push (tau t _) (a := (b l).posts (x l)) ?_
  rw [Box.posts, push_sum]
  exact Finset.sup_le (hit l hl)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
