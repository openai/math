module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Play
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.ScoresBasic

/-! # Consequences on the pool ring -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Scores

open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Type}
variable {P : Pool W} {d : Model k P} (s : Scores A d.R) [s.Play d]

include s in
theorem nontrivial : Nontrivial d.R :=
  ⟨0, 1, fun h => by simpa only [s.rank_zero, s.rank_one, zero_ne_one] using congrArg s.rank h⟩

theorem clear_one : s.Clear 1 := by simpa using s.clear_algebraMap 1

theorem rat_one : s.rat 1 := s.clear_one.rat
theorem strict_one : s.Strict 1 := s.clear_one.strict
theorem strictAt_one (p) : s.StrictAt p 1 := s.clear_one.strictAt p

@[simp] theorem height_one : s.height 1 = 0 := s.clear_one.ht
@[simp] theorem depth_one (p) : s.depth p 1 = 0 := by
  have := s.nontrivial
  exact s.depth_clear _ s.clear_one one_ne_zero
@[simp] theorem tan_one (p) : s.tan p 1 = 1 := s.tan_clear _ s.clear_one
@[simp] theorem tr_one_apply (z) : s.tr z 1 = 1 := s.tr_clear _ s.clear_one
@[simp] theorem q_one (p d) : s.q p d 1 = 1 := (s.q_clear p d s.clear_one).trans s.rank_one

variable {s} {p : A.Pt} {x y : d.R}

theorem Clear.mul (h : s.Clear x) (g : s.Clear y) : s.Clear (x*y) :=
  s.mul.clear h g

theorem Clear.pow (h : s.Clear x) (n : ℕ) : s.Clear (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact s.clear_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem StrictAt.mul (h : s.StrictAt p x) (g : s.StrictAt p y) : s.StrictAt p (x*y) :=
  s.mul.strictAt h g

theorem StrictAt.pow (h : s.StrictAt p x) (n : ℕ) : s.StrictAt p (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact s.strictAt_one p
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Strict.mul (h : s.Strict x) (g : s.Strict y) : s.Strict (x*y) :=
  s.mul.strict h g

theorem Strict.pow (h : s.Strict x) (n : ℕ) : s.Strict (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact s.strict_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

variable (s)

theorem rank_le_one (x) : s.rank x ≤ 1 := by simpa [s.rank_one] using s.mul.rank_left 1 x

theorem rank_unit (x : d.Rˣ) : s.rank ↑x = 1 := by
  refine le_antisymm (s.rank_le_one _) ?_
  simpa [s.rank_one] using s.mul.rank_left ↑x ↑(x⁻¹)

theorem rank_eq_one : s.rank x = 1 ↔ IsUnit x := by
  constructor
  · intro h
    obtain ⟨I,hI⟩ := d.cover x
    obtain ⟨y,_,hxy,hyx⟩ := s.inv_word hI h
    exact ⟨⟨x,y,hxy,hyx⟩, rfl⟩
  · rintro ⟨x, rfl⟩; exact s.rank_unit _

theorem unit (x : d.Rˣ) : s.Inverse s ↑x ↑(x⁻¹) :=
  s.inverse (Units.mul_inv x) (Units.inv_mul x)

include s in
theorem inv_mem {x : d.Rˣ} {I} (h : ↑x ∈ d.onWord I) : ↑(x⁻¹) ∈ d.onWord I := by
  obtain ⟨y,hy,hxy,_⟩ := s.inv_word h (s.rank_unit _)
  have hy' : y = ↑(x⁻¹) := by simpa using congrArg (fun t => (↑(x⁻¹) : d.R) * t) hxy
  exact hy' ▸ hy

theorem strictAt_inv_iff {x : d.Rˣ} (h : s.StrictAt p ↑x) :
    s.StrictAt p ↑(x⁻¹) ↔ IsUnit (s.tan p ↑x) := by
  rw [(s.unit _).strictAt h, s.rank_unit, ← s.rank_tan h, s.rank_eq_one]

theorem isUnit_of_tan (h : s.StrictAt p x) (ht : IsUnit (s.tan p x)) : IsUnit x := by
  rw [← s.rank_eq_one] at ht ⊢
  exact le_antisymm (s.rank_le_one _) (ht ▸ s.rank_tan_le h)

theorem rat_pow (h : s.rat x) (n : ℕ) : s.rat (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact s.rat_one
  | succ n ih => rw [pow_succ]; exact s.mul.rat ih h

theorem depth_pow (p) (h : s.rat x) (n : ℕ) :
    n • s.depth p x ≤ s.depth p (x^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact (add_le_add_left ih _).trans (s.mul.depth _ (s.rat_pow h n) h)
