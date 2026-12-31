module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Heatwave

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open Pair Filter
open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M : Type} [GeneralizedBooleanAlgebra M]
  {y x : Hall S}

def Flaring (d : Deal y x M) : Prop :=
  ∀ (size : ℝ), 0 ≤ size → ∀ i, ∃ g : Gate i,
    len S g.battery = 1 ∧ len S g.input = size ∧
    ∀ j a err, 0 ≤ err → GapBound (d.ker j i a) size err →
      shortage d j g a ≤ err

private theorem absorb {ε V : ℝ} (hε : 0 < ε) (v : 0 ≤ V) :
    ∃ δ, 0 < δ ∧ V * δ ≤ ε := by
  have h : 0 < V + 1 := add_pos_of_nonneg_of_pos v one_pos
  refine ⟨ε / (V + 1), div_pos hε h, ?_⟩
  rw [mul_comm, div_mul_eq_mul_div, div_le_iff₀ h]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le

private theorem cofinal_scale {c : ℚ} (hc : 0 < c) : Tendsto (· * c) atTop atTop :=
  tendsto_atTop.2 fun b => (eventually_ge_atTop (b / c)).mono fun _ h => (div_le_iff₀ hc).mp h

variable {d : Deal y x M} {area : M → ℝ} {κ : ℝ} {dim : ℕ}
  {assay : x.ix → Prop} {broad : ℚ → y.ix → Prop}

theorem Heatwave.fire (h : Heatwave d area κ dim assay broad) (f : Flaring d)
    (add : Mask.Add area) (nn : ∀ a, 0 ≤ area a) (kn : 0 ≤ κ) :
    Flames d area κ dim assay broad := by
  intro J _ c hc Ω ε hε
  let := Fintype.ofFinite J
  let m := ∑ b, (c b : ℝ) ^ dim
  have cp (b) : 0 ≤ (c b : ℝ) := Rat.cast_nonneg.mpr (hc b).le
  have mp : 0 ≤ m := Finset.sum_nonneg fun b _ => pow_nonneg (cp b) _
  obtain ⟨δ,hδ,cost⟩ := absorb hε (mul_nonneg (nn Ω) mp)
  filter_upwards [eventually_ge_atTop 0, eventually_all.2
    fun b => (cofinal_scale (hc b)).eventually (h _ hδ)] with n nnat test
  intro j i broad' assay'
  obtain ⟨p,hp⟩ := (eventually_all.2 fun b => test b (j b) i (broad' b) assay' Ω).exists
  let N := (n : ℝ)^dim
  have npos := Rat.cast_nonneg (K := ℝ) |>.mpr nnat
  have Npos : 0 ≤ N := pow_nonneg npos _
  refine ⟨p, fun a => area a * m * δ * N, ?_, fun a ha => ?_⟩
  · rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, add.sum_parts]
    exact mul_le_mul_of_nonneg_right cost Npos
  obtain ⟨g,hb,hi,cut⟩ := f _ (mul_nonneg kn (nn a)) i
  refine ⟨g,hb,hi,?_⟩
  rw [finsum_eq_sum_of_fintype]
  calc
    _ ≤ ∑ b, (δ * area a * N) * (c b : ℝ)^dim := by
      refine Finset.sum_le_sum fun b _ => cut _ _ _
        (mul_nonneg (mul_nonneg (mul_nonneg hδ.le (nn a)) Npos) (pow_nonneg (cp b) _)) ?_
      simpa only [Rat.cast_mul, mul_pow, ← mul_assoc] using hp b a ha
    _ = area a * m * δ * N := by rw [← Finset.mul_sum]; unfold m; ring

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
