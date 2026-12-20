module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Sep

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

variable (j : Shift J) (m : ℕ)

def contact (s : Finset (Gal(K/ℚ))) :=
  ∑ σ ∈ s, ∑ τ ∈ s, P.c (j,σ) (j,τ)

open Classical
variable {s : Finset (Gal(K/ℚ))} {σ : Gal(K/ℚ)}

lemma contact_insert (h : σ ∉ s) :
    P.contact j (insert σ s) = (∑ τ ∈ s, P.c (j,σ) (j,τ)) * 2 + P.contact j s := by
  unfold contact
  simp only [Finset.sum_insert h,P.c_self,zero_add,Finset.sum_add_distrib]
  rw [show (∑ τ ∈ s, P.c (j,τ) (j,σ)) = ∑ τ ∈ s, P.c (j,σ) (j,τ) from
    Finset.sum_congr rfl (fun _ _ => P.c_symm ..)]
  ring

lemma mult_rest (h : σ ∉ s) :
    mult (P.B j m σ) (∏ τ ∈ s, P.B j m τ) =
      P.q ^ ((∑ τ ∈ s, P.c (j,σ) (j,τ)) * (m*m)) := by
  have d {τ} (ht : τ ∈ s) : (j,σ) ≠ (j,τ) := by rintro e; cases e; contradiction
  rw [mult_prod (fun _ ht => (P.beta_beta (d ht)).powers _ _), Finset.sum_mul,
    ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro τ ht
  rw [(P.beta_beta (d ht)).mult_powers,P.mult_beta_beta (d ht),← pow_mul]

lemma sep_sq :
    rix (P.lat (P.X j ^ m)) (P.sep j m) ^ 2 =
      P.q ^ (P.contact j Finset.univ * (m*m)) := by
  rw [sep, ← P.prod_B]
  suffices ∀ s : Finset (Gal(K/ℚ)),
      rix (P.lat (∏ σ ∈ s, P.B j m σ)) (⨅ σ ∈ s, P.lat (P.B j m σ)) ^ 2 =
        P.q ^ (P.contact j s * (m*m)) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [P.lat_one,rix_of_le,contact]
  | insert σ s h ih =>
    have k : P.lat (∏ σ ∈ s, P.B j m σ) ≤ ⨅ σ ∈ s, P.lat (P.B j m σ) :=
      le_iInf₂ (fun _ h => P.lat_mono (Finset.dvd_prod_of_mem _ h))
    rw [Finset.prod_insert h, Finset.iInf_insert, (P.fork_B j m h).rix_relax k,
      mul_pow, P.mult_rest j m h, ih, ← pow_mul, ← pow_add, P.contact_insert j h]
    ring_nf

lemma linked_sep : Linked (P.lat (P.X j ^ m)) (P.sep j m) := by
  apply linked_of_le (P.lat_sep ..)
  exact pow_ne_zero_iff (by decide : 2 ≠ 0) |>.mp (P.sep_sq j m ▸ pow_ne_zero _ P.q_ne)

variable [IsGalois ℚ K]

lemma contact_mass :
    P.contact j Finset.univ * P.μ =
      Module.finrank ℚ K * ((p.val:ℝ)^(-j.val) * diffLog K p) := by
  rw [contact, Nat.cast_sum, Finset.sum_mul]
  simp_rw [Nat.cast_sum, P.c_sum]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]

lemma gap_sep :
    P.gap (P.lat (P.X j ^ m)) (P.sep j m) =
      m^2 * Module.finrank ℚ K * ((p.val:ℝ)^(-j.val) * diffLog K p) / 2 := by
  rw [P.gap_eq (P.lat_sep ..),len]
  have e := congrArg (fun a : ℕ => Real.log a * P.factor) (P.sep_sq j m)
  simp only [Nat.cast_pow,Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at e
  have f : Real.log P.q * P.factor = P.μ :=
    mul_div_cancel₀ _ P.log_q_pos.ne'
  linear_combination e/2 + (P.contact j Finset.univ : ℝ) * (m:ℝ)^2/2 * f +
    (m:ℝ)^2/2 * P.contact_mass j

end OAI.NumberTheory.RankCircuits.WPrism
