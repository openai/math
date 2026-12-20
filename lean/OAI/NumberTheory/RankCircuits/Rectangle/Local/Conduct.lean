module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Sep

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

def clearance (K : Type) [Field K] [NumberField K] (p : Nat.Primes) : ℕ :=
  ⌈diffLog K p / Real.log p.val⌉₊

variable (j : Shift J) (m : ℕ)

lemma conduct_c (σ : Gal(K/ℚ)) :
    (∑ τ, P.c (j,σ) (j,τ)) ≤ P.e j * clearance K p := by
  rw [← Nat.cast_le (α := ℝ), ← mul_le_mul_iff_left₀ P.μ_pos, Nat.cast_sum, P.c_sum,
    Nat.cast_mul, mul_right_comm (P.e j:ℝ), P.e_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_comm]
  exact (div_le_iff₀ (Real.log_pos (by exact_mod_cast p.property.one_lt))).mp (Nat.le_ceil _)

open Classical

lemma conduct_single (σ) :
    P.pi ^ clearance K p ∈ box (P.β (j,σ)) (P.other j 1 σ) := by
  let x := P.β (j,σ)
  have h : P.U ^ (∑ τ, P.c (j,σ) (j,τ)) ∈ box x (P.other j 1 σ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ),P.c_self,zero_add,
      ← Finset.prod_pow_eq_pow_sum]
    apply box_prod
    intro τ hτ
    have ne : (j,σ) ≠ (j,τ) := fun e => (Finset.mem_erase.mp hτ).1 (congrArg Prod.snd e.symm)
    rw [B,pow_one]
    change _ ∈ box (P.β (j,σ)) _
    rw [P.box_beta ne]
    exact box_right _ _
  have h' : P.pi ∈ box x (P.U ^ P.e j) := by
    have u := P.box_switch (P.beta_dvd_X (j,σ))
    exact u ▸ box_right _ _
  apply box_le (box_left x _) (Ideal.mem_of_dvd _ (pow_dvd_pow P.U (P.conduct_c j σ)) h)
  simpa only [pow_one,← pow_mul] using
    box_pow h' (show 1 + clearance K p ≤ clearance K p + 1 by omega)

lemma conduct_many (σ) :
    P.pi ^ (2*m*clearance K p) ∈ box (P.B j m σ) (P.other j m σ) := by
  rw [mul_comm, pow_mul,
    show P.other j m σ = P.other j 1 σ ^ m by simp [other,B,Finset.prod_pow]]
  exact box_pow (P.conduct_single j σ) (by omega)


lemma conduct :
    P.pp ^ (2*m*clearance K p) ◉ P.sep j m ≤ P.lat (P.X j ^ m) := by
  rw [← unit_scale,P.pp_pow,scale_le]
  intro a ha
  obtain ⟨r,e⟩ := (P.sep_iff j m).mp ha
  refine (P.on_lat _).of_eq (b := P.ι (P.pi ^ (2*m*clearance K p)) *
    P.stitch j m (fun σ => P.ι (r σ))) (by rw [map_mul,e,← map_mul]) ?_
  rw [P.stitch_eq, Finset.mul_sum]
  apply Submodule.sum_mem
  intro σ _
  rw [← P.mul_other j m σ, mul_left_comm]
  apply (P.fork_other j m σ).lands.mpr
  rw [← map_mul,P.ι_cut (P.clean_B ..)]
  exact Ideal.mul_mem_right _ _ (P.conduct_many j m σ)

end OAI.NumberTheory.RankCircuits.WPrism
