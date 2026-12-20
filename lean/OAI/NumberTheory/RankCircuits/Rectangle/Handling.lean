/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Track
public import OAI.NumberTheory.RankCircuits.Rectangle.Standard

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open Real NumberField Module

namespace Kit

variable {K : Type} [Field K] [NumberField K] (k : Kit K)

def surcharge : ℝ := log (finrank ℚ K) + k.cost + 1

theorem surcharge_nonneg : 0 ≤ k.surcharge := by
  have p : 1 ≤ (finrank ℚ K : ℝ) := by exact_mod_cast finrank_pos
  unfold surcharge; linarith [log_nonneg p,k.nonneg]

theorem size_fwd {x : 𝓞 K} {w : ℝ} (h : ∀ i, |(k.b.repr x i : ℝ)| ≤ exp w) (i : Arch K) :
    ‖i x‖ ≤ exp (k.surcharge + w) := by
  apply (k.arch_size h i).trans
  unfold surcharge
  rw [exp_add,exp_add,exp_add,exp_log (by exact_mod_cast finrank_pos)]
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by norm_num))

theorem size_bwd {x : 𝓞 K} {w : ℝ} (h : ∀ i : Arch K, ‖i x‖ ≤ exp w) (i : Arch K) :
    |(k.b.repr x i : ℝ)| ≤ exp (k.surcharge + w) := by
  apply (k.repr_size h i).trans
  unfold surcharge
  rw [exp_add,exp_add,exp_add,exp_log (by exact_mod_cast finrank_pos)]
  simp only [←mul_assoc]
  gcongr
  linarith [add_one_le_exp 1]


theorem size_act {L D : Type} [Fintype L] [Finite D] {A : Matrix D L K} (h : Integral A)
    {x : L → 𝓞 K} {w : ℝ} (hw : ∀ i, |(k.coord L x i : ℝ)| ≤ exp w) (i : D × Arch K) :
    |(k.coord D (Track.act A x) i : ℝ)| ≤ exp (w + rowHt A + 2*k.surcharge) := by
  rw [show w + rowHt A + 2*k.surcharge =
    k.surcharge + (rowHt A + (k.surcharge + w)) by ring]
  obtain ⟨i,r⟩ := i
  apply k.size_bwd (x := Track.act A x i)
  intro s
  have e : ((Track.act A x i : 𝓞 K) : K) = ∑ j, A i j * x j :=
    congrFun (Track.coe_act h x) i
  rw [exp_add, e, map_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_rowHt A s i) (exp_pos _).le)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [map_mul,norm_mul]
  gcongr
  exact k.size_fwd (fun b => hw (j,b)) _

end Kit

namespace Params
variable (z : Params)

@[internal] def overhead : ℝˢ := ★[k := z.kit](k.surcharge)

@[trop_trigger overhead] theorem overhead_mod : 0 ≤ z.overhead ∧ z.u.Mod z.overhead := by
  constructor
  · zstd z; exact kit.surcharge_nonneg
  have e : z.overhead = hlog z.k.dg + z.k.kitCost z.kit + 1 := by standardize; rfl
  rw [e]
  trop [z.fits.kit,z.fits.log_dg]


end Params
end OAI.NumberTheory.RankCircuits.Square
