module

public import OAI.NumberTheory.RankCircuits.Freeze.Ward
public import OAI.NumberTheory.RankCircuits.Spectral.Spectrum
public import OAI.NumberTheory.RankCircuits.Square.RowPrice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral.Spectrum
open Real Square


variable {K : Type*} [Field K] [NumberField K]
variable {L Ω : Type*} [Fintype L] [DecidableEq L]

section

variable (s : Spectrum K L Ω)

theorem rowHt_spec {u : Ω → K} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ (q : Ω) (σ : Arch K), ‖σ (u q)‖ ≤ exp t) :
    rowHt (s.mat u) ≤ log s.den + t := by
  refine rowHt_le.mpr ⟨add_nonneg (log_nonneg (by exact_mod_cast s.den_pos)) ht,
    fun σ i => ?_⟩
  rw [exp_add,exp_log (by exact_mod_cast s.den_pos)]
  exact (s.arch (Place.arch σ).abs (by intro n; simp) (fun q => h q σ) i).1

theorem den_finEmb {p : Nat.Primes} (σ : FinEmb K p) {u : Ω → K} {t : ℝ}
    (h : ∀ q, ‖σ (u q)‖ ≤ t) (i j : L) :
    ‖σ ((s.den:K) * s.mat u i j)‖ ≤ t := by
  refine s.fin (Place.fin ⟨p,σ⟩).abs ?_ h i j
  intro x y
  change ‖σ (x+y)‖ ≤ max ‖σ x‖ ‖σ y‖
  rw [map_add]
  exact IsUltrametricDist.norm_add_le_max ..

theorem den_int {u : Ω → K} (h : ∀ q, IsIntegral ℤ (u q)) :
    Integral ((s.den:K) • s.mat u) :=
  fun i j => integral_of_fin fun _ σ =>
    s.den_finEmb σ (fun q => finEmb_norm_le_one σ ⟨_,h q⟩) i j

theorem den_smul_int {a : K} {u : Ω → K} (h : ∀ q, IsIntegral ℤ (a * u q)) :
    Integral (((s.den:K)*a) • s.mat u) := by
  rw [mul_smul,← map_smul]
  exact s.den_int h

theorem finEmb_of_relPrime {p : Nat.Primes} (σ : FinEmb K p)
    (hd : p.val.Coprime s.den) {u : Ω → K} {t : ℝ}
    (h : ∀ q, ‖σ (u q)‖ ≤ t) (i j : L) :
    ‖σ (s.mat u i j)‖ ≤ t := by
  have e := s.den_finEmb σ h i j
  rwa [map_mul,norm_mul,map_natCast,
    cp_norm_nat_unit.mpr (p.prop.coprime_iff_not_dvd.mp hd),one_mul] at e

end

variable {E : EC.Env} {J : EC.Job E}

/-- Uniform clearable costs on a costed spectrum. -/
theorem float_clear (s : Spectrum J.K L Ω) {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {u : Ω → J.K} (h : ∀ q, (J.floatCost n t).Cost (u q)) :
    Clear (s.mat u) (↑(s.den * E.purge n))
      (2*log s.den + E.apron n + t) := by
  have hd := s.den_pos
  have hp := E.purge_pos n
  have hp' : 0 < ((s.den * E.purge n : ℕ):ℝ) := by positivity
  have ha : 0 ≤ log s.den := log_nonneg (by exact_mod_cast hd)
  have hs : house ((s.den * E.purge n : ℕ):J.K) ≤ log s.den + log (E.purge n) := by
    rw [← log_mul (by positivity) (by positivity), ← Nat.cast_mul]
    exact house_le.mpr ⟨log_nonneg (by exact_mod_cast Nat.mul_pos hd hp), by
      intro; rw [map_natCast, Complex.norm_natCast, exp_log hp']⟩
  refine ⟨Nat.cast_ne_zero.mpr (Nat.mul_pos hd hp).ne', isIntegral_natCast _, ?_, hs.trans ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact s.den_smul_int fun q => J.floatCost_purge (h q)
  · unfold EC.Base.apron; linarith [Nat.cast_nonneg (α := ℝ) n]
  · refine (rowHt_smul ..).trans ((add_le_add hs
      (s.rowHt_spec (t := t+n) (by positivity) (fun q σ => by
        rw [← J.floatCost_arch n t σ]; exact h q (.arch σ)))).trans_eq ?_)
    unfold EC.Base.apron; ring

/-- Uniform clearable costs on a warded spectrum. -/
theorem ward_clear (s : Spectrum J.K L Ω) {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {u : Ω → J.K} (h : ∀ q, J.Ward n t (u q)) :
    Clear (s.mat u) (↑(s.den * E.purge n))
      (2*log s.den + E.apron n + t) :=
  s.float_clear ht fun q => (h q).cost

end OAI.NumberTheory.RankCircuits.Spectral.Spectrum
