module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Map


/-!
# Freed aperture

If the difference of two widths, one allowing a larger reserve, is a
trivial line class, then after a good leg it is still desk-trivial at
the top. Allows shifting to that reserve there too; no loss depending
on the leg.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade
open AG Lab Wall

variable {R R' : Roster} {S : Shape R} {T : Shape R'}
  {σ τ : Type} [Finite σ] [Finite τ]
  {P : Counter S σ} {Q : Counter T τ}

def Swivel (P : Counter S σ) (y u : σ → ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧ 0 ≤ u ∧
  ∃ v : σ → ℝ, δ • u ≤ v ∧ P.desk.trivialOn P.desk.top (P.hor (v-y))

theorem swivel_image {f : P.Map Q} (hf : f.Good)
    {y u v : σ → ℝ} {δ : ℝ} (hd : 0 < δ) (sd : δ ≤ 1) (hu : 0 ≤ u)
    (hv : δ • u ≤ v) (e : P.L (v-y) = 0) :
    Swivel Q (f.wd y) (f.wd u) δ := by
  refine ⟨hd, sd, hf.nonneg hu, f.wd v, ?_, ?_⟩
  · rw [← map_smul, ← sub_nonneg, ← map_sub]
    exact hf.nonneg (sub_nonneg.mpr hv)
  rw [← map_sub, Counter.desk_trivial, Counter.H_hor]
  change Q.Triv (Q.costs.eCost Q.costs.scalar) _
  rw [Q.costs.eCost_scalar]
  obtain ⟨c,hc,eq⟩ := hf.scalar
  have i : P.Triv (c⁻¹ • VDivR.scalar _) (P.L (v-y) - P.M.cl 0) := by
    rw [map_zero,e,sub_zero]
    intro _ _ _ _ _ _
    exact map_zero _
  replace i := hf.triv ((VDivR.eff_scalar _).smul (by positivity)) i
  rwa [map_zero,map_zero,sub_zero,f.fee.map_smul_of_tower,eq,inv_smul_smul₀ hc.ne'] at i

theorem swivel {y u v : σ → ℝ} {δ : ℝ} (hd : 0 < δ) (sd : δ ≤ 1) (hu : 0 ≤ u)
    (hv : δ • u ≤ v) (e : P.L (v-y) = 0) : Swivel P y u δ := by
  simpa using swivel_image Counter.Map.good_id hd sd hu hv e

/-- Uniform reserve at any strictly positive lift. -/
theorem reserve {v : σ → ℝ} (hv : ∀ i, 0 < v i) (u : σ → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ • u ≤ v := by
  obtain ⟨k,hk,a⟩ := (orthant_pos.mpr hv).exists_fits u
  have b : u ≤ k • v := sub_nonneg.mp (orthant_nn.mp a.le.nn_sub)
  refine ⟨(k+1)⁻¹, by positivity, inv_le_one_of_one_le₀ (by linarith), ?_⟩
  intro i
  rw [Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ (by positivity : 0 < k+1)]
  have : u i ≤ k * v i := b i
  linarith [hv i]

end OAI.NumberTheory.Langlands.LatticeModifications.Parade
