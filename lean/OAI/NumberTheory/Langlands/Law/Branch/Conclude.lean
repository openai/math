module

public import OAI.NumberTheory.Langlands.Law.Probe.Double
public import OAI.NumberTheory.Langlands.TreeUpper
public import OAI.NumberTheory.Langlands.Law.Branch.Gap
public import OAI.NumberTheory.Langlands.SeedEventually

/-!
# Reduce binary tree to the flag selector

Also absorbs constants in the quantitative bound, and reduces to
power-of-two depth and square-zero operators.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law
open Real NFlag
open scoped Ac

namespace Branch

def Selector : Prop :=
  ∀ (B : ℕ) (ι : Type) [Fintype ι],
    ∃ (d : ℕ) (D C : ℝ), 0 < C ∧ ∃ k₀, ∀ k, k₀ ≤ k →
    ∀ (A : Ac.{0}) [Abel A] [Measured A] [Tensor A] [TensorMeasured A] [QLinear A],
      SeedEventually A B →
      ∀ x : Leaves (2^k) → Probe A ι, (∀ y, (x y).Nil) →
      ∃ V : A, 0 < len A V ∧
      ∃ (p : ∀ y, Port (x y).obj V) (m : ℕ) (F : NFlag m (Sb (copies (Leaves (2^k)) V))),
        (∀ i, Loss (bipro.map (fun y => (p y).insert ((x y).arr i))) F F d) ∧
        (∀ o y, (F.head o y).Balanced (p y) D) ∧
        ∃ j, gain k * len A (copies (Leaves (2^k)) V) ≤ C * discrepancy F j

private theorem shorten {X Y : Type*} {f : X → Y → ℝ} {δ : ℝ} {m n : ℕ}
    {x : Leaves n → X} (h : IsTree δ f x) (d : m ≤ n) :
    ∃ z : Leaves m → X, IsTree δ f z := by
  let w (l : Leaves m) : Leaves n := fun j => if h : j.val < m then l ⟨_,h⟩ else false
  refine ⟨x ∘ w, ?_⟩
  intro i u
  let i' : Fin n := ⟨i, i.isLt.trans_le d⟩
  obtain ⟨b,hb⟩ := h i' (w u)
  have lift (l) (hl : ∀ j < i, l j = u j) (j) (hj : j < i') : w l j = w u j := by
    have hj' : j.val < m := lt_trans (show j.val < i.val from hj) i.isLt
    simpa [w,hj'] using hl ⟨_,hj'⟩ hj
  exact ⟨b, fun l r hl hr h₀ h₁ => hb _ _ (lift l hl) (lift r hr)
    (by simp [w,i',h₀]) (by simp [w,i',h₁])⟩

private theorem scalar (k₀ : ℕ) (R : ℝ) :
    ∃ C : ℝ, ∀ (n : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      (∀ k : ℕ, k₀ ≤ k → 2^k ≤ n → gain k * δ ≤ R) →
      log (2 + n) ≤ C * ((δ^2)⁻¹ * log (2/δ)) := by
  let B := (max R 1) ^ 2
  have bp : 0 < B := by unfold B; positivity
  let L := |log (B/2)|
  let M := 2 * B * (2*L + 2)
  have lp : 0 ≤ L := abs_nonneg _
  have mp : 0 ≤ M := by unfold M; positivity
  refine ⟨M + 2 * (k₀ + 4), ?_⟩
  intro n δ dp d1 h
  let k := Nat.log 2 n
  let t := log (2/δ)
  have tlo : 1/2 ≤ t := by
    unfold t
    have l : (1:ℝ)/2 ≤ log 2 := by
      linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
    exact l.trans (log_le_log (by norm_num) (by rw [le_div_iff₀ dp]; linarith))
  have bound : log (2 + n) ≤ k + 2 := calc
    _ ≤ log (2 ^ (k+2)) := log_le_log (by positivity) (by
      have h₁ : n < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) n
      exact_mod_cast (show 2+n ≤ 2^(k+2) from by
        have : 1 ≤ 2^(k+1) := Nat.one_le_pow _ _ (by decide)
        rw [pow_succ]
        omega))
    _ ≤ _ := by
      rw [log_pow, Nat.cast_add, Nat.cast_ofNat]
      exact mul_le_of_le_one_right (by positivity)
        ((log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
  have sq : δ ^ 2 ≤ 2*t := by
    refine (pow_le_one₀ dp.le d1).trans ?_
    linarith only [tlo]
  apply bound.trans
  rw [inv_mul_eq_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  change _ ≤ _ * t
  suffices (k : ℝ) * δ^2 ≤ M*t + (k₀+2)*δ^2 by
    linarith only [this, mul_le_mul_of_nonneg_left sq (show (0:ℝ) ≤ k₀+4 by positivity)]
  rcases le_or_gt k (k₀+2) with hk|hk
  · exact le_add_of_nonneg_of_le
      (mul_nonneg mp (by linarith only [tlo]))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (sq_nonneg _))
  apply le_add_of_le_of_nonneg _ (by positivity)
  have hn : n ≠ 0 := by intro hn; simp [k,hn] at hk
  have kp : (1:ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have lk := log_pos kp
  have a : k * δ^2 ≤ B * log k := by
    have g := (h k (by omega) (Nat.pow_log_le_self _ hn)).trans (le_max_left R 1)
    unfold gain at g
    have g' := pow_le_pow_left₀ (by positivity) g 2
    rwa [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ lk] at g'
  have b : (log k - log (B/2) - 2*t) * (2 * B) ≤ k * δ^2 := by
    rw [← le_div_iff₀ (by positivity)]
    have id : log k - log (B/2) - 2*t = log (k * δ^2 / (2*B)) := by
      unfold t
      rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
        log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_pow δ]
      push_cast
      ring
    rw [id]
    exact (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have c : log (B/2) ≤ L * (2*t) :=
    (le_abs_self _).trans (le_mul_of_one_le_right lp (by linarith only [tlo]))
  unfold M
  linarith only [a,b,mul_le_mul_of_nonneg_left c bp.le]


/-- Stronger binary-tree bound, without loglog. -/
theorem bound (sel : Selector) (B : ℕ) (ι : Type) [Fintype ι] :
    ∃ R : ℝ, ∀ {A : Ac.{0}} [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
      [QLinear A], SeedEventually A B →
      ∀ {n} {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ {x : Leaves n → Probe A ι},
      IsTree δ Probe.value x →
      log (2 + n) ≤ R * ((δ^2)⁻¹ * log (2/δ)) := by
  obtain ⟨d,D,C,cp,k₀,s⟩ := sel B ι
  obtain ⟨R,r⟩ := scalar k₀ (2 * C * (2 * (d + 2*D)))
  refine ⟨R, ?_⟩
  intro A _ _ _ _ _ seed n δ dp d1 x h
  apply r _ _ dp d1
  intro k hk kn
  obtain ⟨z,hz⟩ := shorten h kn
  let z' y := (z y).double
  have ht : IsTree (δ/2) Probe.value z' := by
    intro i u
    obtain ⟨b,hb⟩ := hz i u
    refine ⟨b, ?_⟩
    intro l r hl hr il ir
    rw [Probe.value_double, Probe.value_double, ← add_div]
    exact div_le_div_of_nonneg_right (hb _ _ hl hr il ir) (by norm_num)
  obtain ⟨V,v,p,m,F,L,bal,j,g⟩ := s _ hk A seed z' (fun y => Probe.nil_double _)
  have k' := discrepancy_le p L bal ht j
  apply le_of_mul_le_mul_right _ (show 0 < len A (copies (Leaves (2^k)) V) by
    rw [len_copies, card_leaves]
    positivity)
  linarith only [mul_le_mul_of_nonneg_left k' cp.le, mul_le_mul_of_nonneg_left g dp.le]

theorem bound_original (sel : Selector) (B : ℕ) (ι : Type) [Fintype ι] :
    ∃ R : ℝ, ∀ {A : Ac.{0}} [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
      [QLinear A], SeedEventually A B →
      ∀ {n} {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ {x : Leaves n → Probe A ι},
      IsTree δ Probe.value x → log (2 + n) ≤ R * treeBound δ := by
  obtain ⟨r,h⟩ := bound sel B ι
  have l₄ : 0 < log (log 4) := log_pos (by
    have l : (1:ℝ)/3 ≤ log (3/2) := by
      linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 3/2)]
    calc 1 ≤ log ((3/2)^3) := by rw [log_pow]; push_cast; linarith only [l]
         _ < log 4 := log_lt_log (by norm_num) (by norm_num))
  refine ⟨|r| / log (log 4), ?_⟩
  intro A _ _ _ _ _ seed n δ dp d1 x t
  refine (h seed dp d1 t).trans ?_
  have l : log (log 4) ≤ log (log (4/δ)) :=
    log_le_log (log_pos (by norm_num))
      (log_le_log (by norm_num) (by rw [le_div_iff₀ dp]; linarith))
  have : 0 ≤ log (2/δ) := log_nonneg (by rw [le_div_iff₀ dp]; linarith)
  rw [treeBound, div_mul_eq_mul_div, le_div_iff₀ l₄, mul_assoc]
  gcongr
  exact le_abs_self _

theorem tree (sel : Selector) : TreeAPI where
  bound B ι _ := by
    obtain ⟨C,h⟩ := bound_original sel B ι
    exact ⟨C, fun s => h s.seedEventually⟩

end Branch
end OAI.NumberTheory.Langlands.Law

