module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keep.Column
public import OAI.NumberTheory.Langlands.LatticeModifications.Bank
public import OAI.NumberTheory.Langlands.Witt.Frame.FrameQ

/-!
# Exponent accounting for off-band comparisons

Buffer n: entrywise denominators of the frame and its inverse
are cleared by multiplying by p^n (integral means in image of Ainf).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keep

open Matrix Fr
variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "inc" => algebraMap A R

def Clear (n : ℕ) (X : Fr p ι) : Prop :=
  ∀ i j, (p.val : R)^n * X.val i j ∈ (inc).range

def Buffer (n : ℕ) (X : Fr p ι) : Prop :=
  Clear n X ∧ Clear n X⁻¹

variable {n m : ℕ} {X Y : Fr p ι}

lemma Clear.weaken (h : Clear n X) (le : n ≤ m) : Clear m X := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  intro i j
  rw [add_comm, pow_add, mul_assoc]
  exact mul_mem (pow_mem (natCast_mem ..) _) (h ..)

lemma Clear.mul (hx : Clear n X) (hy : Clear m Y) : Clear (n+m) (X * Y) := by
  intro i j
  rw [Units.val_mul, Matrix.mul_apply, pow_add, Finset.mul_sum]
  apply sum_mem; intro k _
  rw [mul_mul_mul_comm]
  exact mul_mem (hx ..) (hy ..)

lemma Clear.grid (hx : Clear n X) :
    ∃ M : Matrix ι ι A, ((p.val : ℚ)^n) • X.val = M.map inc := by
  choose x h using hx
  refine ⟨Matrix.of x, ?_⟩
  ext i j : 1
  rw [Matrix.smul_apply, Algebra.smul_def, map_pow, map_natCast]
  exact (h i j).symm

lemma Buffer.weaken (h : Buffer n X) (le : n ≤ m) : Buffer m X :=
  ⟨h.1.weaken le, h.2.weaken le⟩

lemma Buffer.mul (hx : Buffer n X) (hy : Buffer m Y) : Buffer (n+m) (X * Y) :=
  ⟨hx.1.mul hy.1, by rw [_root_.mul_inv_rev, add_comm]; exact hy.2.mul hx.2⟩

private lemma clear_show (g : GL ι A) : Clear 0 (showMat g) :=
  fun i j => by rw [pow_zero, one_mul]; exact ⟨_, rfl⟩

lemma buffer_show (g : GL ι A) : Buffer 0 (showMat g) :=
  ⟨clear_show _, by rw [← map_inv]; exact clear_show _⟩

lemma buffer_one : Buffer 0 (1 : Fr p ι) := by
  simpa only [map_one] using buffer_show (p := p) (ι := ι) 1

open _root_.OAI.NumberTheory.Langlands.Witt

private lemma Clear.frob (hx : Clear n X) :
    Clear n (GeneralLinearGroup.map Frame.frob.toRingHom X) := by
  intro i j
  obtain ⟨x, ex⟩ := hx i j
  refine ⟨Witt.frob x, ?_⟩
  change inc _ = _ * Frame.frob (X.val i j)
  rw [← Frame.frob_algebraMap, ex, map_mul, map_pow, map_natCast]

lemma Buffer.frob (hx : Buffer n X) :
    Buffer n (GeneralLinearGroup.map Frame.frob.toRingHom X) :=
  ⟨hx.1.frob, by rw [← map_inv]; exact hx.2.frob⟩

variable {E : Type}

lemma Buffer.contra {X : Fr p (Fin m)} (hx : Buffer n X) :
    Buffer n (MGL.contragredient X) := by
  refine ⟨fun i j => hx.2 j i, ?_⟩
  rw [← map_inv]
  intro i j
  change _ * (X⁻¹⁻¹).val j i ∈ _
  rw [inv_inv]
  exact hx.1 ..

private lemma clear_diag (step : Step m E) (f : E) : Clear 1 (step.diag (piUnit p) f) := by
  classical
  intro i j
  change _ * Gauge.matrix (step.diag (piUnit p)) f i j ∈ _
  rw [pow_one, Step.matrix_diag, diagonal_apply]
  rcases eq_or_ne i j with rfl|ne
  · rw [ite_eq_left rfl]
    split
    · split
      · rw [pi_val]; exact mul_mem (natCast_mem ..) (natCast_mem ..)
      rw [← pi_val, Units.mul_inv]
      exact one_mem _
    rw [mul_one]; exact natCast_mem ..
  rw [ite_eq_right ne, mul_zero]; exact zero_mem _

lemma buffer_diag (step : Step m E) (f : E) : Buffer 1 (step.diag (piUnit p) f) :=
  ⟨clear_diag _ _, by simpa only [Step.diag_rev, Pi.inv_apply] using clear_diag (p := p) step.rev f⟩

variable {σ : BankSpec}

private lemma clear_fill (r : σ.shelf ι) {x : σ.Bank R} (hx : ∀ l f, Clear n (x l f)) :
    Clear n (r.fill x) := by
  intro i j
  induction i, j using r.entry_induction
  case diag => rw [r.fill_diag]; exact hx ..
  case other h => rw [r.fill_other _ h, mul_zero]; exact zero_mem _
  case row h =>
    rw [r.fill_row _ h]; split
    · rw [mul_one]; exact pow_mem (natCast_mem ..) _
    rw [mul_zero]; exact zero_mem _

lemma buffer_fill (r : σ.shelf ι) {x : σ.Bank R} (hx : ∀ l f, Buffer n (x l f)) :
    Buffer n (r.fill x) :=
  ⟨clear_fill _ (fun l f => (hx l f).1),
    by rw [← map_inv]; exact clear_fill _ (fun l f => (hx l f).2)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Keep
