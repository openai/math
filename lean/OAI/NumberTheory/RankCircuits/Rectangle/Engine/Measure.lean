/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Atlas

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

open DeskTheory FMeasure

lemma wt_total (k₀ : StationField) (p : Nat.Primes) :
    ∑ _v : FinEmb k₀.K p, wt k₀.K = 1 := by
  simp [wt, FinEmb, Embeddings.card, Module.finrank_pos.ne']

def measure : FMeasure A.Chip :=
  ((count (Finset.univ : Finset (FinEmb k₀.K p))).density (fun _ => wt k₀.K)
    (by simp [wt])).bind fun v =>
    ((count Finset.univ).density (fun i => (A.g.cell i).b * (A.g.cell i).mu)
      (fun i _ => mul_nonneg (A.g.cell i).pos'.le (A.g.cell i).mu_pos.le)).map (Chip.mk v)

lemma measure_eval (f) : A.measure.eval f = ∑ v, wt k₀.K *
    ∑ i, ((A.g.cell i).b * (A.g.cell i).mu) * f ⟨v,i⟩ := by
  simp [measure]

lemma measure_vary (f : A.g.Tile → ℝ) :
    A.measure.eval (fun c => f c.i) = ∑ i, ((A.g.cell i).b * (A.g.cell i).mu) * f i := by
  rw [A.measure_eval]; dsimp; rw [← Finset.sum_mul, wt_total, one_mul]

lemma mass_est :
    ell p ≤ A.measure.mass ∧ A.measure.mass ≤ (1+A.g.err) * ell p := by
  rw [← A.measure.eval_one, A.measure_vary (fun _ => 1), ← A.g.shell_ell]
  simp only [mul_one, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun i _ => A.g.cell_upper i),
    Finset.sum_le_sum (fun i _ => A.g.cell_over i)⟩

end Atlas


namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

@[internal] def dust (p : HPrime) := ★[A := z.atlas p](A.g.err)
@[internal] def cloud (p : HPrime) : HMeasure (z.chip p) := ★[A := z.atlas p](A.measure)

omit [PrismAPI] in
lemma inv_large (r : ℝˢ) :
    0 < r → (0 < hexp (-r) ∧ hexp (-r) ≤ r⁻¹) := by
  standardize
  intro h
  exact ⟨Real.exp_pos _,by
    rw [Real.exp_neg]; exact inv_anti₀ h (by linarith [Real.add_one_le_exp r])⟩

@[trop_trigger dust] lemma dust_fine (p : HPrime) :
    0 < z.dust p ∧ z.dust p ≤ hexp (-z.n) ∧ hexp (-z.n) ≤ (z.n:ℝˢ)⁻¹ := by
  rw [← and_assoc]; refine ⟨?_, (inv_large _ (by trop)).2⟩
  astd
  exact ⟨a₀.g.err_pos,a₀.fine⟩

open HMeasure

lemma mass_cloud (hp : z.Has p) :
    mass (z.cloud p) =ₐ[z.G.v] p.log := by
  obtain ⟨h,k⟩ : p.log ≤ mass (z.cloud p) ∧
      mass (z.cloud p) ≤ (1+z.dust p) * p.log := by astd; exact a₀.mass_est
  rw [add_mul] at k
  trop

lemma mod_cloud (hp : z.Has p) : z.G.ModMass (z.cloud p) :=
  ⟨by trop [z.mass_cloud hp]⟩

end Params
end OAI.NumberTheory.RankCircuits.Square
