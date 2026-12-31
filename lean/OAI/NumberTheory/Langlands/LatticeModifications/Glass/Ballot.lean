module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.CellDrop
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Chandelier

/-!
# Quotes for notes in a score box
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass


open Depths
open scoped Ac
set_option autoImplicit false

universe u
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]

open Crystal.Singer
open scoped Classical

variable {X : C} {ι : Type} [DecidableEq ι]

/-- A set of steps from the corner. -/
structure Trips (ι : Type) where
  used : Finset ι
  lo : ι → ℝ
  hi : ι → ℝ
  up (i) : i ∈ used → lo i ≤ hi i

def Trips.step (w : Trips ι) (i : ι) := Function.update w.lo i (w.hi i)

lemma Trips.le (w : Trips ι) {i} (h : i ∈ w.used) : w.lo ≤ w.step i := by
  intro j
  by_cases hj : j = i
  · simpa [step, hj] using w.up i h
  · simp [step, hj]

def Trips.charge (w : Trips ι) (p : ι → Pitch) (i : ι) :=
  if i ∈ w.used then
    (p i).atGap (w.lo i) - (p i).atGap (w.hi i)
  else (p i).atGap (w.lo i)

lemma Trips.charge_nonneg (w : Trips ι) (p) (i) : 0 ≤ w.charge p i := by
  unfold charge
  split
  · exact sub_nonneg.mpr ((p i).anti (w.up _ (by assumption)))
  · exact Pitch.nonneg ..

/-- Quote localized on slots in `A`. Clear all costs outside A.
High-corner fee modulo any neighbors in the listed directions. -/
structure Ballot (h : ℝ) (A : Finset ι) (u : (ι → ℝ) → ℝ)
    (p : ι → Pitch) (T : (ι → ℝ) → (ι → ℝ) → Sb X) : Prop where
  same {t r x y} : (∀ i ∈ A, t i = r i) → (∀ i ∈ A, x i = y i) → T t x = T r y
  anti (t) : Antitone (T t)
  killed (t x) : Killed h (T t x).obj
  cost (t) (w : Trips ι) (z) :
    (∀ i ∈ A, i ∈ w.used → T t (w.step i) ≤ z) →
      drop (T t w.lo) z ≤ u t * ∏ i ∈ A, w.charge p i

namespace Ballot

variable {h : ℝ} {A : Finset ι} {u : (ι → ℝ) → ℝ} {p : ι → Pitch}
  {T : (ι → ℝ) → (ι → ℝ) → Sb X}

lemma price (ok : Ballot h A u p T) (t x) :
    rate (T t x) ≤ u t * ∏ i ∈ A, (p i).atGap (x i) := by
  simpa [drop_free, Trips.charge] using ok.cost t ⟨∅, x, x, by simp⟩ ⊥ (by simp)

lemma budget (ok : Ballot h A u p T) (t x) (hu : 0 ≤ u t) : rate (T t x) ≤ u t :=
  (ok.price t x).trans (mul_le_of_le_one_right hu
    (Finset.prod_le_one₀ (fun _ _ => Pitch.nonneg ..) (fun _ _ => Pitch.le_one ..)))

omit [LocalCore C] in
lemma skip (ok : Ballot h A u p T) (t) (w : Trips ι) {i} (hi : i ∉ A) :
    T t (w.step i) = T t w.lo :=
  ok.same (fun _ _ => rfl) fun _ hj =>
    Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..

omit [LocalCore C] in
lemma change (ok : Ballot h A u p T)
    {p' : ι → Pitch} (e : ∀ i ∈ A, p i = p' i) : Ballot h A u p' T where
  same := ok.same
  anti := ok.anti
  killed := ok.killed
  cost t w z v := by
    rw [Finset.prod_congr (s₂ := A) (g := w.charge p) rfl
      (fun i hi => by unfold Trips.charge; rw [e i hi])]
    exact ok.cost _ _ _ v

lemma single {a : ι} (R : ℝ → ℝ → Sb X) (kill : ∀ t x, Killed h (R t x).obj)
    (ok : ∀ t, Plucked (R (t a)) (u t) (p a)) :
    Ballot h {a} u p (fun t x => R (t a) (x a)) where
  same ht hx := by rw [ht a (by simp), hx a (by simp)]
  anti t _ _ hx := (ok t).anti (hx _)
  killed _ _ := kill ..
  cost t w z v := by
    rw [Finset.prod_singleton, Trips.charge]
    split
    · rename_i ha
      have pay : R (t a) (w.hi a) ≤ z := by simpa [Trips.step] using v a (by simp) ha
      exact (drop_anti pay).trans ((ok t).diff (w.up a ha))
    · exact (rate_push ..).trans ((ok t).cap _)

end Ballot

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
