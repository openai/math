module

public import OAI.NumberTheory.RankCircuits.Prism
import OAI.NumberTheory.RankCircuits.Spindle.Different

public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Spindle

private def prismOfLoom {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} {v : FinEmb K p} {J : ℤ} (P : Loom v J) : WPrism v J where
  R := Surface p (Spindle.period K p)
  u := Surface.u
  μ := P.μ
  map := P.map
  e := P.e
  Xi := P.Xi
  β := P.β
  c := P.overlap
  q_gt := Surface.residue_card
  p_prime := Surface.p_prime
  u_prime := Surface.u_prime
  p_ndvd := Surface.p_ndvd
  u_ndvd := Surface.u_ndvd
  maximal := Surface.maximal
  μ_pos := P.μ_pos
  teich := P.teich
  teich_norm := P.teich_norm
  e_pos := P.e_pos
  e_mul := P.e_mul
  ζ_lifts := P.ζ_lifts
  Xi_eq := P.Xi_eq
  prod_beta := P.prod_beta
  beta_reg := P.beta_reg
  beta_dvd := P.beta_dvd
  U_not := P.U_not
  p_not := P.p_not
  beta_unit := P.beta_unit
  beta_card := P.beta_card
  c_eq := P.overlap_eq
  c_symm := P.overlap_symm
  c_self := P.overlap_self
  c_sum := P.overlap_sum
  c_sum_ne := P.overlap_sum_ne
  c_residue := P.overlap_residue
  c_norm := P.overlap_same_norm
  c_frob := P.overlap_frob
  ram_lb := P.ram_lb


theorem prismAPI : PrismAPI where
  fine v J ε h := by
    obtain ⟨P,hP⟩ := Loom.fine v J ε h
    exact ⟨prismOfLoom P,hP⟩
  local_frac {K} _ _ {p} v x hx := by
    obtain ⟨a,ha,hb⟩ := weak_single v 1 (by simp)
      (fun w => 1 / (1 + ‖w x‖)) (fun _ => by positivity)
    have h1 : ‖v a‖ = 1 := by
      rw [← norm_one (α := Cp p)]
      apply cp_norm_eq_of_sub_lt
      rw [norm_one,← map_one v]
      exact (ha v rfl).trans_le (div_le_self zero_le_one (le_add_of_nonneg_right (norm_nonneg _)))
    have h2 (w : FinEmb K p) : ‖w (a * x)‖ ≤ 1 := by
      by_cases he : padAV w = padAV v
      · change padAV w _ ≤ _
        rw [he]; change ‖v _‖ ≤ _; rwa [map_mul,norm_mul,h1,one_mul]
      rw [map_mul,norm_mul]
      apply le_trans _ ((le_div_iff₀ (by positivity : 0 < 1 + ‖w x‖)).mp (hb w he).le)
      gcongr
      exact le_add_of_nonneg_left zero_le_one
    obtain ⟨z,hz,hi⟩ := clear_p _ h2
    exact ⟨(z : 𝓞 K) * a,⟨_,hi⟩,by simp [hz,h1],by
      change (z : K) * (a : K) * x = (z : K) * ((a : K) * x)
      exact mul_assoc ..⟩

end OAI.NumberTheory.RankCircuits
