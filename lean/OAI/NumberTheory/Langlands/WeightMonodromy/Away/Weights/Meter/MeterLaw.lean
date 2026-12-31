module

public import OAI.NumberTheory.Langlands.FinLaw.Basic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Meter

/-!
# Transfer of diagnostic across finite laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Meter

set_option autoImplicit false

/-- Precision for clipping panel readings. -/
def fuzz (n : ℕ) : ℝ := 1 / (1024 * ((n:ℝ)+1))
lemma fuzz_pos (n : ℕ) : 0 < fuzz n := by unfold fuzz; positivity
lemma fuzz_le_one (n : ℕ) : fuzz n ≤ 1 := by
  unfold fuzz; apply div_le_one_of_le₀ <;> linarith [Nat.cast_nonneg (α := ℝ) n]

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {n : ℕ}

lemma dist_add_left (x y z : Score2 L) : dist (x+y) (x+z) ≤ dist y z := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg,
    dist_sq_eq, add_energy, add_energy, dist_sq_eq y z]
  have a := superadd x z x
  have b := superadd x z y
  rw [pairing_comm (x+_) x, pairing_self] at a
  rw [pairing_comm z y,pairing_comm (x+_) y] at b
  linarith [superadd x y (x+z), pairing_comm x z]

lemma dist_add (x y x' y' : Score2 L) :
    dist (x+y) (x'+y') ≤ dist x x' + dist y y' :=
  (dist_triangle _ (x'+y) _).trans (add_le_add
    (by simpa only [add_comm y] using dist_add_left y x x') (dist_add_left ..))

lemma dist_tail {s s' : Fin n → Score2 L}
    (h : ∀ k, dist (s k) (s' k) ≤ fuzz n) (i : Fin (n+1)) :
    dist (tail s i) (tail s' i) ≤ n * fuzz n := by
  apply le_trans (b := ((n:ℝ)-i.val) * fuzz n)
  · induction i using Fin.reverseInduction with
    | last => simp [last]
    | cast i ih =>
      rw [step,step,Fin.val_castSucc]
      apply (dist_add ..).trans
      push_cast [Fin.val_succ] at ih
      linarith [h i]
  · exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (fuzz_pos _).le

lemma pair_near {x x' y y' : Score2 L}
    (dx : dist x x' ≤ fuzz n)
    (dy : dist y y' ≤ n * fuzz n)
    (hx : dist x 0 ≤ 2) (hy : dist y 0 ≤ n) :
    |pairing x y - pairing x' y'| ≤ 1 / 256 := by
  apply (abs_sub_le _ (pairing x' y) _).trans
  have a := (abs_pairing_sub_le x x' y).trans (mul_le_mul dx hy dist_nonneg (fuzz_pos _).le)
  have hx' : dist x' 0 ≤ 3 := by
    rw [dist_comm] at dx
    linarith [dist_triangle x' x 0, fuzz_le_one n]
  have b := (abs_pairing_sub_le y y' x').trans
    (mul_le_mul dy hx' dist_nonneg (by have := fuzz_pos n; positivity))
  rw [pairing_comm y,pairing_comm y'] at b
  apply (add_le_add a b).trans
  unfold fuzz
  field_simp
  linarith

variable {α : Type*}

def testPair (μ ν : FinLaw α) (x y : α → Score2 L) (ε : ℝ) : Prop :=
  |μ.expect (fun a => pairing (x a) (y a)) - ν.expect (fun a => pairing (x a) (y a))| ≤ ε

lemma transfer {s s' : α → Fin n → Score2 L} (k : Fin (n+1))
    {μ ν : FinLaw α} (unit : ∀ a i, dist (s a i) 0 = 1)
    (ds : ∀ a i, dist (s a i) (s' a i) ≤ fuzz n)
    {x x' : α → Score2 L} (dx : ∀ a, dist (x a) (x' a) ≤ fuzz n)
    (hx : ∀ a, dist (x a) 0 ≤ 2)
    (test : testPair μ ν x' (fun a => tail (s' a) k) (1/128)) :
    testPair μ ν x (fun a => tail (s a) k) (1/64) := by
  let f := fun a => pairing (x a) (tail (s a) k)
  let f' := fun a => pairing (x' a) (tail (s' a) k)
  have d (a) : |f a - f' a| ≤ 1/256 :=
    pair_near (dx a) (dist_tail (ds a) _) (hx a) (size _ (unit a) _)
  have e (p : FinLaw α) : |p.expect f - p.expect f'| ≤ 1/256 := by
    rw [← p.expect_sub]
    exact abs_le.mpr ⟨p.le_expect (fun a _ => (abs_le.mp (d a)).1),
      p.expect_le (fun a _ => (abs_le.mp (d a)).2)⟩
  change |μ.expect f - ν.expect f| ≤ 1/64
  change |μ.expect f' - ν.expect f'| ≤ 1/128 at test
  simp only [abs_le] at e test ⊢
  constructor <;> linarith [e μ,e ν]

lemma audible_bound {s : α → Fin n → Score2 L} {u j : Score2 L} {i : Fin n}
    {μ ν : FinLaw α}
    (test : testPair μ ν (fun a => s a i) (fun a => tail (s a) i.succ) (1/64))
    (test_u : testPair μ ν (fun _ => u) (fun a => tail (s a) i.succ) (1/64))
    (test_j : testPair μ ν (fun _ => j) (fun a => tail (s a) i.succ) (1/64))
    (low : ∀ a ∈ ν.support, diag (s a) u j i ≤ 1/32) :
    μ.expect (fun a => diag (s a) u j i) ≤ 1/10 := by
  have h := ν.expect_le low
  simp only [diag, FinLaw.expect_sub, FinLaw.expect_add] at h ⊢
  rw [testPair, abs_le] at test test_u test_j
  linarith

lemma impossible (hn : 0 < n) {s : α → Fin n → Score2 L}
    {u j : Score2 L} {μ : FinLaw α}
    (high : ∀ a ∈ μ.support, n / 8 ≤ ∑ i, diag (s a) u j i)
    (low : ∀ i, μ.expect (fun a => diag (s a) u j i) ≤ 1/10) : False := by
  have h := μ.le_expect high
  rw [μ.expect_sum] at h
  have b := h.trans (Finset.sum_le_sum (fun i _ => low i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at b
  linarith [show (0:ℝ) < n by positivity]

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Meter
