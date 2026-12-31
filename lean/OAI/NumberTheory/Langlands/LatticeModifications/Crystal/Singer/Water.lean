module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Arena
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Credit
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Credit.Read
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Grid

/-! The reservoir of tolerances for reading charge certificates. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
open scoped Topology
open Filter

private def stock (d k : ℕ) : Set Tolerance :=
  {T | ∀ {S n : Type} [Fintype S] [Fintype n] [Nonempty n]
      {R : ℝ} {x y : n → ℝ} {z : ℝ},
    Fintype.card S = k → R ≤ (1 + T.δ) ^ (d * k) → z ∈ Set.Icc 0 1 →
    (∀ {α : Type} [Fintype α] (c : Cells S α) {G}, 0 < G →
      Nonempty (Credit c d G R x y z)) → Pass T x y z}

private lemma tendsto_factor (d k : ℕ) :
    Tendsto (factor d k) atTop (𝓝 1) := by
  convert ((tendsto_poly d).const_mul (d.factorial:ℝ)).pow k using 1
  · ext g
    rw [factor, ← mul_pow, levy]
    ring
  · have hf : 0 < (d.factorial : ℝ) := by positivity
    rw [one_div, mul_inv_cancel₀ hf.ne', one_pow]

private lemma exists_stock {d k : ℕ} (hd : 0 < d) {ε : ℝ} (he : 0 < ε) :
    ∃ T ∈ stock d k, T.ε ≤ ε := by
  let η := ε / 7
  have hp : 0 < η := by dsimp [η]; positivity
  obtain ⟨m, hm, M, hc⟩ := Cells.exists_good hd k hp
  obtain ⟨N, hN⟩ := exists_nat_gt (M ^ 2 / η ^ 2)
  rw [div_lt_iff₀ (pow_pos hp _)] at hN
  have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hi' := (hi.const_add 1).pow (d*k)
  rw [add_zero, one_pow] at hi'
  obtain ⟨δ, hδ, hδ', hδ''⟩ := ((hi.eventually (ge_mem_nhds (mul_pos hp hm.1))).and
    ((hi'.eventually (ge_mem_nhds (lt_add_of_pos_right _ hp))).and
      (show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin))).exists
  obtain ⟨G, hG, hf⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_factor d k).eventually
      (Icc_mem_nhds (sub_lt_self _ hp) (lt_add_of_pos_right _ hp)))).exists
  refine ⟨⟨ε, δ, N, he, hδ''⟩, ?_, le_rfl⟩
  intro S n _ _ _ R x y z hk hr hz hc'
  subst k
  obtain ⟨α, _, c, hg⟩ := hc S rfl
  obtain ⟨b⟩ := hc' c hG
  have h : 7 * η ≤ ε := by dsimp [η]; linarith
  exact b.pass hg hp hm h hδ hN.le hf (hr.trans hδ') hz

public def water : Reservoir where
  available := stock
  adequate _ _ hd _ _ he := exists_stock hd he

public theorem water_pass {d k : ℕ} {T : Tolerance} (ht : T ∈ water.available d k)
    {S n : Type} [Fintype S] [Fintype n] [Nonempty n]
    {R : ℝ} {x y : n → ℝ} {z : ℝ}
    (hk : Fintype.card S = k) (hr : R ≤ (1 + T.δ) ^ (d * k)) (hz : z ∈ Set.Icc 0 1)
    (hc : ∀ {α : Type} [Fintype α] (c : Cells S α) {G}, 0 < G →
      Nonempty (Credit c d G R x y z)) :
    Pass T x y z :=
  ht hk hr hz hc

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
