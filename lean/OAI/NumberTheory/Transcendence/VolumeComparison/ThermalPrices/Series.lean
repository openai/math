module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ThermalPrices.Cost
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Mesh
import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.LocalPrices

/-!
# Thermal prices of series

Take finite sums using soft width; geometric majorant; pass to the limit.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice PeriodBounds Puiseux Tensor
open Filter Topology

variable (f : ValuationType) {t : ℝ} (P : f.Price t)
variable {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X)

theorem continuous_cost_down :
    Continuous (fun x : X → f.Top => f.cost P L (f.down ∘ x)) := by
  cases f
  · exact Thermal.continuous_ρ continuous_const L continuous_id'
  · rename_i b
    let : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue (ValuationType.frost b).Top :=
      ⟨NormedField.toAbsoluteValue _, fun x y => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ultrametric
        ((ValuationType.frost b).down x) ((ValuationType.frost b).down y)⟩
    let : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.IsNorm (ValuationType.frost b).Top := ⟨fun _ => rfl⟩
    exact (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.restrict (ValuationType.frost b).down (fun _ => rfl) P).continuous L

theorem cost_mesh {J : Type} [Fintype J] (e : J → ℕ+) (m : J → ℤ) (H : J → ℝ)
    (hp : ∀ j, 0 < H j)
    {g : (J → ℤ) → X → f.Top} {x : X → f.Top}
    (hsum : HasSum g x) (hx : f.down ∘ x ≠ 0) (b : ℝ)
    (hb : ∀ a, f.down ∘ g a ≠ 0 →
        0 ≤ a + m ∧ Real.log (f.cost P L (f.down ∘ g a)) ≤ b - depth e H (a + m))
    {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) {r : ℝ}
    (hr : r = Flat.width s + t) :
    Real.log (f.cost P L (f.down ∘ x)) ≤ b + r * geo e (r⁻¹ • H) := by
  have pr : 0 < r := hr.symm ▸
    add_pos_of_nonneg_of_pos (OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.width_nonneg s) (cost_tpos f P)
  let k := r⁻¹
  have pk : 0 < k := inv_pos.mpr pr
  have ekey : f.cost P L (f.down ∘ x) ^ k ≤ Real.exp (k*b + geo e (k • H)) := by
    apply le_of_tendsto (((continuous_cost_down f P L).rpow_const
      (fun _ => .inr pk.le)).continuousAt.tendsto.comp hsum)
    refine Eventually.of_forall fun S => ?_
    rw [Function.comp_apply]
    calc
      _ ≤ ∑ a ∈ S, f.cost P L (f.down ∘ g a) ^ k := by
        rw [show f.down ∘ ∑ a ∈ S, g a = ∑ a ∈ S, f.down ∘ g a by funext; simp]
        rw [← S.sum_attach, ← S.sum_attach, show k = _ from congrArg Inv.inv hr]
        exact cost_sum f P hs hL (fun a : S => f.down ∘ g a)
      _ ≤ _ := by
        refine sum_le_geo (h := k • H) e (fun j => mul_pos pk (hp j)) m S fun a ha => ?_
        have hn : f.down ∘ g a ≠ 0 := by
          intro he
          simp [he,cost_zero,Real.zero_rpow pk.ne'] at ha
        refine ⟨(hb a hn).1, (Real.log_le_iff_le_exp ha).mp ?_⟩
        rw [depth_smul, ← mul_sub, Real.log_rpow (cost_pos f P L hn)]
        exact mul_le_mul_of_nonneg_left (hb a hn).2 pk.le
  have pc := cost_pos f P L hx
  apply (mul_le_mul_iff_right₀ pk).mp
  rw [← Real.log_rpow pc, mul_add]
  unfold k
  rw [inv_mul_cancel_left₀ pr.ne']
  exact (Real.log_le_iff_le_exp (Real.rpow_pos_of_pos pc _)).mpr ekey

end OAI.NumberTheory.Transcendence.VolumeComparison
