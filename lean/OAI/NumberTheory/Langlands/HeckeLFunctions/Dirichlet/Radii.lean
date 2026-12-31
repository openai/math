module

public import OAI.NumberTheory.Langlands.FinPlace.Valuation
public import OAI.NumberTheory.Langlands.PlacesRational
public import OAI.NumberTheory.Langlands.UnitFiltration

/-!
# Conductor radii
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet

open _root_.NumberField
open scoped Classical

variable (v : FinPlace ℚ) (N : ℕ) [NeZero N]

theorem norm_prime :
    ‖(v.p.val : v.Comp)‖ = ‖(uniformizer v.Comp : v.Comp)‖ := by
  rw [v.norm_p, v.norm_uniformizer_comp]
  simp [FinPlace.scale]

theorem prime_unif : IsUnif (v.p.val : v.Comp) := by
  apply (ordRadius_strictAnti v.Comp).injective
  rw [ordRadius_ord, norm_prime, ordRadius_one]

theorem norm_one {n : ℕ} (h : ¬v.p.val ∣ n) : ‖(n : v.Comp)‖ = 1 := by
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one _ _) (not_lt.mp ?_)
  have hx : ¬ v.toPlace.abv (n : 𝓞 ℚ) < 1 := by
    rwa [v.abv_int_lt_one_iff, v.natCast_mem]
  rw [← v.toPlace.norm_algebraMap] at hx
  simpa using hx

theorem norm_other (w : FinPlace ℚ) (h : w ≠ v) : ‖(v.p.val : w.Comp)‖ = 1 :=
  norm_one w fun hd => h (FinPlace.p_injective
    (Subtype.ext ((Nat.prime_dvd_prime_iff_eq w.p.prop v.p.prop).mp hd)))

theorem radius :
    ‖(N : v.Comp)‖ = ordRadius v.Comp (N.factorization v.p.val) := by
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self N v.p.val]
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, norm_prime,
    norm_one v (Nat.not_dvd_ordCompl v.p.prop (NeZero.ne N)), mul_one, ordRadius_natCast]

theorem mem_filtration (x : v.Compˣ) :
    x ∈ unitFiltration v.Comp (N.factorization v.p.val) ↔
    ‖(x : v.Comp)‖ = 1 ∧ ‖(x : v.Comp) - 1‖ ≤ ‖(N : v.Comp)‖ := by
  rw [mem_unitFiltration, radius, ← ordRadius_ord (x.val - 1)]
  refine and_congr_right fun _ => ⟨fun h => (ordRadius_strictAnti _).antitone h, fun h => ?_⟩
  exact not_lt.mp fun e => h.not_gt (ordRadius_strictAnti _ e)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet
