module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Physical
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Compensation

/-!
Mesh estimates for the calendar.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Calendar

open Supply Filter
open scoped Topology

open Lane

/-- All positive syntactic batches have enormous capacity. -/
-- See also private `fat` for stripes in Enamel/Skein.
private theorem history_big {n b : ℕ} (h : 1 ≤ b) : n.factorial ≤ (history b n).card := by
  apply le_trans _ (Finset.card_le_card (history_mono n h))
  let l : Lane := ⟨n,0,{(0,0)}⟩
  have p : l ∈ pool n := by simp [pool,l]
  have : (Finset.range n.factorial).image (l.step 0 0 (0,0)) ⊆ history 1 n := by
    intro t v
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp v
    rw [history]
    refine Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨_,p,
      Finset.mem_biUnion.mpr ⟨0,by simp,?_⟩⟩))
    exact mem_cell_iff.mpr (.inl (.inl ⟨(0,0),by simp [l],i,
      (Finset.mem_range.mp h).trans_le (Nat.le_mul_of_pos_left _ (by
        unfold capacity; omega)),rfl⟩))
  simpa [Finset.card_image_of_injective _ (show Function.Injective (l.step 0 0 (0,0)) from
      fun _ _ => congrArg Token.idx)] using Finset.card_le_card this

private theorem cube {n : ℕ} (h : 16 ≤ n) : n^3 ≤ n.factorial := by
  induction n, h using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ n h ih =>
    rw [Nat.factorial_succ]
    calc
      _ ≤ (2*n)^3 := by gcongr; omega
      _ = 8 * n^3 := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) ih

theorem mesh_small {n : ℕ} (h : 16 ≤ n) :
    (n:ℝ)^2 * mesh n ≤ 1 / (n:ℝ) := by
  have p : 0 < n := by omega
  have r := Nat.factorial_pos n
  simp only [mesh, Rat.cast_inv, Rat.cast_natCast, ← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_succ]
  exact_mod_cast cube h

theorem thin_small (n : ℕ) : thin n ≤ mesh n := by
  unfold thin mesh
  have k := Nat.factorial_pos n
  rw [inv_le_inv₀ (by positivity) (by positivity)]
  exact_mod_cast (history_big (n := n) (Nat.succ_pos n)).trans
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)))

end OAI.NumberTheory.Langlands.LatticeModifications.Calendar

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

open Calendar Filter
open scoped Topology

theorem tuneOff :
    Tendsto (fun n : ℕ => ((n:ℝ)^2 + 1) * ((mesh n : ℝ) + thin n)) atTop (𝓝 0) := by
  have p (n : ℕ) : 0 ≤ (mesh n : ℝ) ∧ 0 ≤ (thin n : ℝ) := by
    unfold mesh thin
    constructor <;> positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_natCast_atTop_atTop.const_div_atTop 4)
    (.of_forall fun n => mul_nonneg (by positivity) (add_nonneg (p n).1 (p n).2)) ?_
  filter_upwards [eventually_ge_atTop 16] with n h
  have hp : 1 ≤ (n:ℝ)^2 := one_le_pow₀ (by exact_mod_cast le_trans (by decide) h)
  calc
    _ ≤ ((n:ℝ)^2 + (n:ℝ)^2) * ((mesh n : ℝ) + mesh n) :=
      mul_le_mul (by gcongr) (by gcongr; exact_mod_cast thin_small n)
        (add_nonneg (p n).1 (p n).2) (by positivity)
    _ ≤ _ := by
      rw [show (4:ℝ) / n = 4 * (1 / n) by ring]
      linarith only [mesh_small h]

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
