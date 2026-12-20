module
public import OAI.NumberTheory.RankCircuits.Pas.CRT

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Recess
open Real Filter

variable {K : Type} [Field K] [NumberField K] {q : Nat.Primes}

def fee (K : Type) [Field K] [NumberField K] (q : Nat.Primes) (N n : ℕ) :=
  adelicCost K + (N:ℝ)^2 + n * log q.val

lemma fee_nonneg (N n : ℕ) : 0 ≤ fee K q N n := by
  have := rdLog_nonneg K
  have := log_nonneg (by exact_mod_cast q.prop.one_lt.le : (1:ℝ) ≤ q.val)
  unfold fee adelicCost
  positivity

def err (q : Nat.Primes) (n : ℕ) := (q.val:ℝ)⁻¹ ^ n

structure Hit (q : Nat.Primes) (N n : ℕ) (x : FinEmb K q → K) (z y : K) : Prop where
  arch : ∀ σ : Arch K, ‖σ y‖ ≤ exp (fee K q N n)
  aim : ∀ v : FinEmb K q, ‖v (y - x v)‖ ≤ err q n
  away : ∀ p ≠ q, ∀ v : FinEmb K p, ‖v (y-z)‖ ≤ 1
  recess : ∀ p ≠ q, p.val ≤ N → ∀ v : FinEmb K p, ‖v (y-z)‖ < 1

open Divisor

private def targets (x : FinEmb K q → K) (z : K) : Place K → K
  | .arch _ => -z
  | .fin ⟨p,v⟩ => if h : p=q then x (h ▸ v) - z else 0

private lemma support (x : FinEmb K q → K) (z : K) :
    ∀ᶠ v in cofinite, targets x z v = 0 := by
  filter_upwards [(Set.finite_range (Place.arch (K:=K))).compl_mem_cofinite,
    (Set.finite_range (fun v : FinEmb K q => Place.fin ⟨q,v⟩)).compl_mem_cofinite]
  rintro (σ|⟨p,v⟩) h k
  · exact (h ⟨_,rfl⟩).elim
  by_cases he : p=q
  · subst p; exact (k ⟨_,rfl⟩).elim
  simp [targets,he]

/-- Approximate place targets; tails approx z. -/
lemma hit [PlaceAPI] (N n : ℕ) (x : FinEmb K q → K) (z : K)
    (hx : ∀ v w : FinEmb K q, (∀ a, ‖v a‖ = ‖w a‖) → x v = x w) :
    ∃ y, Hit q N n x z y := by
  have good : ∀ {v w}, v.abs = w.abs → targets x z v = targets x z w := by
    rintro (σ|⟨p,v⟩) (τ|⟨r,w⟩) e
    · rfl
    · exact (arch_fin_ne _ _ e).elim
    · exact (arch_fin_ne _ _ e.symm).elim
    have he : ∀ a, ‖v a‖ = ‖w a‖ := DFunLike.congr_fun e
    obtain rfl := Pas.fin_same_below v w he
    by_cases eq : p=q
    · subst p; simp [targets,hx v w he]
    simp [targets,eq]
  let d := N.factorial * q.val^n
  have Npos := N.factorial_pos
  have qpos := q.prop.pos
  have dne : (d:K) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold d; positivity)
  let a : Divisor K := arch (adelicCost K) + prin (d:K)
  obtain ⟨b,_,h⟩ := PlaceAPI.approx a (by simp [a]) _ (support x z) good

  have fin {p} (v : FinEmb K p) :
      ‖v (b - targets x z (.fin ⟨p,v⟩))‖ ≤ ‖(d : Cp p)‖ := by
    specialize h (.fin ⟨p,v⟩)
    simp only [a,Divisor.add_apply,arch_fin,zero_add,prin_apply] at h
    change ‖v _‖ ≤ exp (log ‖v _‖) at h
    rwa [exp_log (norm_pos_iff.mpr ((map_ne_zero v).mpr dne)), map_natCast] at h
  have away {p} (v : FinEmb K p) (ne : p ≠ q) : ‖v (b+z-z)‖ ≤ ‖(d : Cp p)‖ := by
    simpa [targets,ne] using fin v
  have nn p (m : ℕ) : ‖(m : Cp p)‖ ≤ 1 := by
    rw [cp_norm_nat]; simpa using Padic.norm_int_le_one (p:=p.val) m
  refine ⟨b+z,?_,?_,fun p ne v => (away v ne).trans (nn ..),?_⟩
  · intro σ
    specialize h (.arch σ)
    simp only [targets,sub_neg_eq_add,a,Divisor.add_apply,arch_arch,prin_apply] at h
    change ‖σ _‖ ≤ exp (_ + log ‖σ _‖) at h
    refine h.trans (exp_le_exp.mpr ?_)
    rw [map_natCast,Complex.norm_natCast]
    unfold d fee
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_pow,log_pow,←add_assoc]
    gcongr
    have := log_le_log (by positivity)
      (by exact_mod_cast N.factorial_le_pow : (N.factorial:ℝ) ≤ N^N)
    rw [log_pow] at this
    rw [pow_two]
    exact this.trans (mul_le_mul_of_nonneg_left (log_le_self (by positivity)) (by positivity))
  · intro v
    rw [show b + z - x v = b - targets x z (.fin ⟨q,v⟩) by simp only [targets,dite_eq_left]; ring]
    refine (fin v).trans ?_
    simp only [d, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow,cp_norm_p,err]
    exact mul_le_of_le_one_left (by positivity) (nn ..)
  · intro p ne le v
    exact (away v ne).trans_lt (cp_norm_nat_lt.mpr
      (dvd_mul_of_dvd_left (Nat.dvd_factorial p.prop.pos le) _))

lemma err_nonneg (n) : 0 ≤ err q n := by unfold err; positivity
lemma err_lt {n} (h : 0 < n) : err q n < 1 := pow_lt_one₀ (by positivity)
  (inv_lt_one_of_one_lt₀ (by exact_mod_cast q.prop.one_lt : (1:ℝ) < q.val)) h.ne'

variable {N n : ℕ} {x : FinEmb K q → K} {y z : K}

lemma Hit.bound (h : Hit q N n x z y) (unit : z = 0 ∨ z = 1) {p} (ne : p ≠ q) (v : FinEmb K p) :
    ‖v y‖ ≤ 1 := by
  rw [←sub_add_cancel y z,map_add]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le (h.away p ne v) (by rcases unit with rfl|rfl <;> simp))

end OAI.NumberTheory.RankCircuits.Crystal.Recess
