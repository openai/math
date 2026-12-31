module

public import OAI.NumberTheory.Langlands.Jensen.Power.Trial
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Propagating terminal estimates to expressions

Paper 1 calculus:jensen. "Decks" index the required finite reach.
`Safe` controls a trailing point after any phrase and tune up to
a given length. `Expands` is a continuation-style expansion bound:
if the tail satisfies this control, then even with a given expression
prepended, loss is at most cost times the error parameter.
This estimate composes along tensor products.

No direct manipulation of lists of expanded summands is needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Jensen.Power

open Rack

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}
  {Ω : Type*}

structure Deck (S : LMS C) (Ω : Type*) where
  letters : Gens S Ω
  tones : Set (Ω → ℝ)

namespace Deck

variable (D : Deck S Ω) (P : Trial Ω) (i : Side)

inductive Phrase : ℕ → ∀ {A : Row C}, (Ω → S A) → Prop
  | letter {A : Row C} {x} (hx : x ∈ D.letters A) : Phrase 1 x
  | mul {A B : Row C} {x : Ω → S A} {y : Ω → S B} {m n} (hx : Phrase m x) (hy : Phrase n y) :
      Phrase (m + n) (fun t => S.mul (x t) (y t))

inductive Tune : ℕ → (Ω → ℝ) → Prop
  | zero : Tune 0 (fun _ => 0)
  | tone {h} (hh : h ∈ D.tones) : Tune 1 h
  | add {h g m n} (hh : Tune m h) (hg : Tune n g) :
      Tune (m + n) (fun t => h t + g t)

structure Safe (k : ℕ) (u : Ω → S A) (e : ℝ) : Prop where
  bare {n h} (hn : n ≤ k) (hh : D.Tune n h) :
    P.loss i (fun t => shift (u t) (h t)) ≤ e
  phrase {n h} (hn : n ≤ k) (hh : D.Tune n h) {B : Row C} {w : Ω → S B}
      {m} (hm : m ≤ k) (hw : D.Phrase m w) :
    P.loss i (fun t => S.mul (w t) (shift (u t) (h t))) ≤ e

def Expands (x : Ω → S A) (k : ℕ) (c : ℝ) : Prop :=
  ∀ ⦃P : Trial Ω⦄ ⦃B : Row C⦄ ⦃u : Ω → S B⦄ ⦃e⦄, D.Safe P i k u e →
    P.loss i (fun t => S.mul (x t) (u t)) ≤ c * e

variable {D P i} {k l : ℕ} {e c c' : ℝ} {u x : Ω → S A} {y : Ω → S B}

lemma Safe.loss (hu : D.Safe P i k u e) : P.loss i u ≤ e := by
  simpa only [shift_zero] using hu.bare (Nat.zero_le _) .zero

lemma Safe.mono (hu : D.Safe P i k u e) (hl : l ≤ k) :
    D.Safe P i l u e where
  bare hn := hu.bare (hn.trans hl)
  phrase hn hh _ _ _ hm := hu.phrase (hn.trans hl) hh (hm.trans hl)

lemma Safe.consumeTune (hu : D.Safe P i (k+l) u e) {n h} (hn : n ≤ l) (hh : D.Tune n h) :
    D.Safe P i k (fun t => shift (u t) (h t)) e where
  bare ha hg := by
    simp only [shift_shift]
    exact hu.bare (by omega) (hh.add hg)
  phrase ha hg _ _ _ hb hw := by
    simp only [shift_shift]
    exact hu.phrase (by omega) (hh.add hg) (by omega) hw

lemma Safe.consume (hu : D.Safe P i (k+l) u e) {n h} (hn : n ≤ l) (hh : D.Tune n h)
    {m} (hm : m ≤ l) (hy : D.Phrase m y) :
    D.Safe P i k (fun t => S.mul (y t) (shift (u t) (h t))) e where
  bare ha hg := by
    simp only [← S.mul_shift, shift_shift]
    exact hu.phrase (by omega) (hh.add hg) (by omega) hy
  phrase ha hg _ w _ hb hw := by
    simp only [← S.mul_shift, shift_shift]
    rw [← P.loss_mul_assoc _ w y]
    exact hu.phrase (by omega) (hh.add hg) (by omega) (hw.mul hy)

lemma Expands.safe (hy : D.Expands i y k c) (hu : D.Safe P i (k+l) u e) :
    D.Safe P i l (fun t => S.mul (y t) (u t)) (c * e) where
  bare hn hh := by
    simp only [← S.mul_shift]
    exact hy (hu.consumeTune hn hh)
  phrase hn hh _ w _ hm hw := by
    simp only [← S.mul_shift]
    rw [← P.loss_mul_assoc _ w y, ← P.loss_act _ _ ((Row.Iso.mulComm ..).mul (.refl _))]
    simp only [S.act_mul, S.act_mulComm, S.act_refl]
    rw [P.loss_mul_assoc _ y w]
    exact hy (hu.consume hn hh hm hw)

namespace Expands

lemma letter (hx : x ∈ D.letters A) : D.Expands i x 1 1 := by
  intro P B u e hu
  simpa only [shift_zero, one_mul] using hu.phrase (Nat.zero_le _) .zero le_rfl (.letter hx)

lemma const (a : S A) : D.Expands i (fun _ => a) k 1 := by
  intro P B u e hu
  rw [one_mul, P.loss_mul_comm _ (fun _ => a), P.loss_mul_left]
  exact hu.loss

lemma mono (hx : D.Expands i x k c) (le : k ≤ l) : D.Expands i x l c :=
  fun _ _ _ _ hu => hx (hu.mono le)

lemma act (hx : D.Expands i x k c) (j : A.Iso B) :
    D.Expands i (fun t => S.act j (x t)) k c := by
  intro P E u e hu
  have h := hx hu
  rw [← P.loss_act _ _ (j.mul (.refl E))] at h
  simpa only [S.act_mul, S.act_refl] using h

lemma sum (hx : D.Expands i x k c) (hy : D.Expands i y k c) (a : A.Same B) :
    D.Expands i (fun t => S.sum a (x t) (y t)) k c := by
  intro P E u e hu
  rw [← P.loss_act _ _ (.sumMul a _)]
  simp only [S.act_sumMul]
  exact Trial.loss_sum_le (hx hu) (hy hu) _

lemma bound (hx : D.Expands i x k c) (hu : D.Expands i u k c') :
    D.Expands i (fun t => i.bound (x t) (u t)) k (c + c') := by
  intro P B v e hv
  simp only [bound_mul, add_mul]
  exact (P.loss_bound _ _ _).trans (add_le_add (hx hv) (hu hv))

lemma mul (hx : D.Expands i x k c) (hy : D.Expands i y l c') :
    D.Expands i (fun t => S.mul (x t) (y t)) (k + l) (c * c') := by
  intro P E u e hu
  rw [P.loss_mul_assoc _ x y u, mul_assoc]
  exact hx (hy.safe (hu.mono (Nat.add_comm k l).ge))

lemma tone (hx : D.Expands i x k c) {h} (hh : h ∈ D.tones) :
    D.Expands i (fun t => shift (x t) (h t)) (k + 1) c := by
  intro P B u e hu
  simpa only [S.mul_shift, S.shift_mul] using hx (hu.consumeTune le_rfl (.tone hh))

lemma loss (hx : D.Expands i x k c)
    (h₀ : ∀ {n h}, n ≤ k → D.Tune n h →
      P.loss i (fun t => shift (0 : S 1) (h t)) ≤ e)
    (h : ∀ {n h}, n ≤ k → D.Tune n h → ∀ {A m} {w : Ω → S A},
      m ≤ k → D.Phrase m w → P.loss i (fun t => shift (w t) (h t)) ≤ e) :
    P.loss i x ≤ c * e := by
  rw [← P.loss_mul_left _ _ (0 : S 1)]
  refine hx ⟨h₀, ?_⟩
  intro n g hn hg B w m hm hw
  simp only [S.mul_shift, ← S.shift_mul]
  rw [P.loss_mul_left _ (fun t => shift (w t) (g t))]
  exact h hn hg hm hw

end Expands

open Filter

lemma eventually_expands {g : Gens S Ω} {H : (Ω → ℝ) → Prop}
    (hx : Rack.Word H S g x)
    {α : Type*} {l : Filter α} {d : α → Deck S Ω}
    (hg : ∀ {A} {y}, y ∈ g A → ∀ᶠ a in l, y ∈ (d a).letters A)
    (hh : ∀ {h}, H h → ∀ᶠ a in l, h ∈ (d a).tones) :
    ∀ᶠ a in l, ∃ k, (d a).Expands i x k 1 := by
  induction hx with
  | var hy => exact (hg hy).mono fun _ h => ⟨_, .letter h⟩
  | const z => exact .of_forall fun _ => ⟨0, .const z⟩
  | act j _ ih => exact ih.mono fun _ ⟨_, h⟩ => ⟨_, h.act j⟩
  | sum b _ _ il ir =>
    filter_upwards [il, ir] with a ⟨k, hk⟩ ⟨m, hm⟩
    exact ⟨max k m, (hk.mono (le_max_left ..)).sum (hm.mono (le_max_right ..)) b⟩
  | mul _ _ il ir =>
    filter_upwards [il, ir] with a ⟨k, hk⟩ ⟨m, hm⟩
    exact ⟨k + m, by simpa only [one_mul] using hk.mul hm⟩
  | shift h _ ih =>
    filter_upwards [ih, hh h] with a ⟨k, hk⟩ ha
    exact ⟨_, hk.tone ha⟩

end Deck
end OAI.NumberTheory.Langlands.Jensen.Power
