module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.FrameNorms
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ShearDetection
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.SmallError

/-! # Passing a fixed linear test
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

variable {ι : Type}

lemma frac_add {B : DigitBand ι} (h : Straddles B) (x y : Labels B) :
    ∃ r : ι → Set.Icc (-1:ℤ) 0,
      fracVec (x + y) = fracVec x + fracVec y + fun i => ((r i : ℤ):ℝ) := by
  have a (i) : fracVec (x+y) i = Int.fract (x.xy i + y.xy i) := by
    simp only [fracVec, Labels.xy, Pi.add_apply, Word.xy_eq, ← mul_add]
    rcases DigitRing.frac_add (x i) (y i) with e | e
    · rw [e]
    · rw [← e, mul_add, mul_one]
      have t : tick (B i).hi = (↑(Digit.val ^ (B i).hi.toNat : ℕ) : ℝ) := by
        rw [Nat.cast_pow, ← tick_nat, Int.toNat_of_nonneg (h.apply i).2]
      rw [t, Int.fract_add_natCast]
  have e (i) : ∃ r : Set.Icc (-1:ℤ) 0, fracVec (x+y) i =
      fracVec x i + fracVec y i + (r:ℤ) := by
    obtain ⟨r,er⟩ := Int.fract_add (x.xy i) (y.xy i)
    have lo := Int.fract_add_fract_le (x.xy i) (y.xy i)
    have hi := Int.fract_add_le (x.xy i) (y.xy i)
    have q : -1 ≤ (r:ℝ) ∧ (r:ℝ) ≤ 0 := by constructor <;> linarith
    rw [a, fracVec, fracVec]
    have qi : -1 ≤ r ∧ r ≤ 0 := by exact_mod_cast q
    refine ⟨⟨r,qi⟩, ?_⟩
    change _ = _ + (r:ℝ); linarith
  choose r er using e
  exact ⟨r, funext er⟩

variable [Fintype ι] {α β : Type} {A : α → Arena} {m : ∀ i, Meter (A i)}
variable {U : Filter α} {k : α → ℝ} {B : α → DigitBand ι} {u : ℝ}
variable {a b : ∀ i, A i (Labels (B i))}

variable {key : α → β}

abbrev QueryBound (U : Filter α) (k : α → ℝ) (key : α → β) (m : ∀ i, Meter (A i)) (u : ℝ)
    (a : ∀ i, A i (Labels (B i))) (q : Query ι) : Prop :=
  Pass U k key m u a (fun _ => ask q)

lemma QueryBound.smul {p : Query ι} (hp : QueryBound U k key m u a p) (c : ℂ) :
    QueryBound U k key m u a (c • p) := by
  intro Q _ w hw bd
  let w' i q := c * w i q
  have e (i) : tone (ask (B := B i) (c • p)) (w (key i)) = tone (ask p) (w' (key i)) := by
    ext; simp [ask, tone, w']; ring
  simp only [e]
  apply hp
  · intro i
    obtain ⟨π,hπ⟩ := hw i
    exact ⟨π, fun q => by simp [w', hπ]⟩
  · obtain ⟨D,hd⟩ := bd
    refine ⟨‖c‖ * D, fun i q => ?_⟩
    simp only [w', norm_mul]
    gcongr
    exact hd _ _

variable [∀ i, Fold (A i)]

lemma QueryBound.add {p q : Query ι} (hp : QueryBound U k key m u a p)
    (hq : QueryBound U k key m u a q) (s : Season U k m) :
    QueryBound U k key m u a (p + q) := by
  intro Q _ w hw bd
  apply faint_of_bound (faint_add (hp Q w hw bd) (hq Q w hw bd))
  filter_upwards [s.laws] with i hi
  obtain ⟨_,h⟩ := hi
  exact ⟨h.nonneg .., h.toneAdd ..⟩

lemma split_quest {B : α → DigitBand Duo} {a : ∀ i, A i (Labels (B i))}
    (s : Season U k m) :
    QueryBound U k key m u a plusQ ∧ QueryBound U k key m u a minusQ ↔
      ∀ i, QueryBound U k key m u a (coordQ i) := by
  constructor
  · rintro ⟨hp,hn⟩ ⟨⟨⟩,(_|_)⟩
    · rw [show coordQ ((),false) = (1/2:ℂ) • (plusQ + minusQ) by
        ext x; simp [plusQ, minusQ, pairQ]; ring]
      exact (hp.add hn s).smul _
    · rw [show coordQ ((),true) = (-Complex.I/2) • plusQ + (Complex.I/2) • minusQ by
        ext x; simp [plusQ, minusQ, pairQ]
        linear_combination (coordQ ((),true) x) * Complex.I_sq]
      exact (hp.smul _).add (hn.smul _) s
  · intro h
    have hτ (τ : ℂ) : QueryBound U k key m u a (pairQ τ) :=
      (h _).add ((h _).smul τ) s
    exact ⟨hτ _, hτ _⟩

lemma QueryBound.pull [Arena.Laws] {q : Query ι} (hb : QueryBound U k key m u b q)
    (s : Season U k m) {l} (hl : l ≤ u)
    (lowA : ∀ᶠ i in U, Lower l (a i)) (lowB : ∀ᶠ i in U, Lower l (b i))
    (room : ∀ᶠ i in U, Straddles (B i))
    (hd : Faint U k (fun i => displacement id (a i) (b i))) :
    QueryBound U k key m u a q := by
  intro Q _ w hw bd
  obtain ⟨d,d0,hw'⟩ : ∃ d : ℝ, 0 ≤ d ∧ ∀ i j, ‖w i j‖ ≤ d := by
    obtain ⟨d,h⟩ := bd
    exact ⟨max d 0, le_max_right .., fun i j => (h i j).trans (le_max_left ..)⟩
  let R := ι → Set.Icc (-1:ℤ) 0
  apply faint_of_bound (faint_add
    (faint_add (faint_mul 2 (hb Q w hw bd)) (faint_mul 2 hd))
    (faint_const s.grows (4 * (‖q‖ * d) + 2 * (u-l) * √(width R))))
  filter_upwards [s.laws, lowA, lowB, room] with i hi la lb room
  obtain ⟨_,h⟩ := hi
  refine ⟨h.nonneg .., ?_⟩
  choose r hr using frac_add room
  rw [← displacement_neg id]
  refine h.pull hl la lb _ _ _ (fun x => r x.2 x.1)
    (fun v : R => q (fun i => (v i : ℤ))) ?_ d0 (norm_nonneg _) ?_ (hw _) (hw' _)
  · intro x
    simp [ask, hr]
  · intro v
    apply (q.le_opNorm _).trans
    apply mul_le_of_le_one_right (norm_nonneg _)
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs, abs_le]
    exact_mod_cast And.intro (v i).2.1 ((v i).2.2.trans zero_le_one)

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
