module
public import OAI.NumberTheory.RankCircuits.Place.API
public import OAI.NumberTheory.RankCircuits.Square.RowHt

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open Real Square Filter

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}


omit [NumberField K] in
lemma fin_same_below {q : Nat.Primes} (v : FinEmb K p) (w : FinEmb K q)
    (h : ∀ a, ‖v a‖ = ‖w a‖) : p = q := by
  have e := h p.val
  rw [map_natCast,map_natCast,cp_norm_p] at e
  have lt : ‖(p.val : Cp q)‖ < 1 := by
    rw [← e]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)
  have d := cp_norm_nat_lt.mp lt
  exact Subtype.ext (((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp d).symm)

lemma small_lift [PlaceAPI] (d : ℕ) (x : FinEmb K p → K)
    (h : ∀ v : FinEmb K p, ‖v (x v)‖ ≤ 1)
    (hx : ∀ v w : FinEmb K p, (∀ a, ‖v a‖ = ‖w a‖) → x v = x w) :
    ∃ y : K, IsIntegral ℤ y ∧
      (∀ σ : Arch K, ‖σ y‖ ≤ exp (adelicCost K + d * log p.val)) ∧
      (∀ v : FinEmb K p, ‖v (y - x v)‖ ≤ (p.val : ℝ)⁻¹ ^ d) := by
  let b : Place K → K
    | .arch _ => 0
    | .fin ⟨q,w⟩ => if he : q = p then x (he ▸ w) else 0
  have bf : ∀ᶠ v in cofinite, b v = 0 := by
    filter_upwards [(Set.finite_range (fun v : FinEmb K p => Place.fin ⟨p,v⟩)).compl_mem_cofinite]
    rintro (σ|⟨q,w⟩) v
    · rfl
    by_cases e : q=p
    · subst q; exact (v ⟨_,rfl⟩).elim
    simp [b,e]
  have bu : ∀ {v w : Place K}, v.abs = w.abs → b v = b w := by
    rintro (σ|⟨q,v⟩) (τ|⟨r,w⟩) e
    · rfl
    · exact (Divisor.arch_fin_ne _ _ e).elim
    · exact (Divisor.arch_fin_ne _ _ e.symm).elim
    have he : ∀ a, ‖v a‖ = ‖w a‖ := DFunLike.congr_fun e
    obtain rfl := fin_same_below v w he
    by_cases eq : q=p
    · subst q; simpa [b] using hx v w he
    simp [b,eq]
  let a : Divisor K := Divisor.arch (adelicCost K) + Divisor.prin ((p.val:K)^d)
  obtain ⟨y,_,hy⟩ := PlaceAPI.approx a (by simp [a,-Divisor.prin_pow]) b bf bu
  have pp : (p.val : K)^d ≠ 0 := pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)
  have arch (σ : Arch K) : ‖σ y‖ ≤ exp (adelicCost K + d * log p.val) := by
    have u := hy (.arch σ)
    simp only [b,a,sub_zero,Divisor.add_apply,Divisor.arch_arch,Divisor.prin_apply] at u
    change ‖σ y‖ ≤ exp (_ + log ‖σ _‖) at u
    simpa [Real.log_pow] using u
  have fin {q} (v : FinEmb K q) :
      ‖v (y - b (.fin ⟨q,v⟩))‖ ≤ ‖(p.val : Cp q)‖^d := by
    have u := hy (.fin ⟨q,v⟩)
    simp only [a,Divisor.add_apply,Divisor.arch_fin,zero_add,Divisor.prin_apply] at u
    change ‖v _‖ ≤ exp (log ‖v _‖) at u
    rw [exp_log (norm_pos_iff.mpr ((map_ne_zero v).mpr pp)), map_pow,map_natCast,norm_pow] at u
    exact u
  have cost : (Divisor.arch (adelicCost K + d * log p.val)).Cost y := by
    rintro (σ|⟨q,v⟩)
    · exact arch σ
    rw [Divisor.arch_fin,exp_zero]
    change ‖v y‖ ≤ 1
    rw [← sub_add_cancel y (b (.fin ⟨q,v⟩)),map_add]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le
      ((fin v).trans (pow_le_one₀ (norm_nonneg _) ?_)) ?_)
    · rw [cp_norm_nat]; simpa using Padic.norm_int_le_one (p:=q.val) p.val
    · by_cases e : q=p
      · subst q; simpa [b] using h v
      · simp [b,e]
  exact ⟨y,(Divisor.cost_arch.mp cost).1,arch,fun v => by simpa [b,cp_norm_p] using fin v⟩


lemma small_lift_matrix [PlaceAPI] {I J : Type*} [Finite I] [Finite J] [Nonempty J]
    (d : ℕ) (X : FinEmb K p → Matrix I J K)
    (h : ∀ (v : FinEmb K p) i j, ‖v (X v i j)‖ ≤ 1)
    (hx : ∀ v w : FinEmb K p, (∀ a, ‖v a‖ = ‖w a‖) → X v = X w) :
    ∃ Y : Matrix I J K, Integral Y ∧
      rowHt Y ≤ adelicCost K + d * log p.val + log (Nat.card J) ∧
      (∀ (v : FinEmb K p) i j,
        ‖v (Y i j - X v i j)‖ ≤ (p.val : ℝ)⁻¹ ^ d) := by
  choose y ok arch fin using fun i j =>
    small_lift d (fun v => X v i j) (fun v => h v i j) (fun v w e => by rw [hx v w e])
  refine ⟨Matrix.of y,ok,?_,fun v i j => fin i j v⟩
  let := Fintype.ofFinite J
  rw [rowHt_le,Nat.card_eq_fintype_card]
  refine ⟨?_,fun σ i => ?_⟩
  · have a : 0 ≤ log p.val := log_nonneg (by exact_mod_cast p.prop.one_lt.le)
    have b : 0 ≤ log (Fintype.card J) := log_nonneg (by exact_mod_cast Fintype.card_pos)
    have := rdLog_nonneg K
    unfold adelicCost; positivity
  · rw [exp_add,exp_log (by positivity),mul_comm]
    exact (Finset.sum_le_sum (fun j _ => arch i j σ)).trans_eq (by simp)

end OAI.NumberTheory.RankCircuits.Pas
