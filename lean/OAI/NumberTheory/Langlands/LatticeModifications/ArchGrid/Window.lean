module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid
public import OAI.NumberTheory.Langlands.CubeChart.Coupled.Coupling
import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid.ArchGridAsymptotic
import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid.Ruler
import OAI.NumberTheory.Langlands.LatticeModifications.Sizes
import OAI.NumberTheory.Langlands.Tiling
import OAI.NumberTheory.Langlands.CubeChart.CubeCover

/-!
# Tiling for upper bounds

To estimate on the wide exterior cube via estimates on tiny physical
cubes, we need:
* a cover by translates, priced according to the rank factor;
* direct comparison of close pairs.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid

open Filter _root_.Topology Real

noncomputable section

variable {H : Type} [Group H]

public structure Window (q : Gears) (x : Chip) (C D : CubeChart H q.g)
    (m : Micro) (ℓ ε η δ α : ℝ) : Prop where
  bound : ∀ g ∈ D.cube (spot m), ‖coord q x m D g‖ ≤ scale q x m * spot m / 2
  cover : ∃ (n : ℕ) (o : Fin n → H),
    n * ((1+η) * factor q x m (spot m)) ≤ (1+ε) * factor q x m ℓ ∧
    ∀ g ∈ C.cube ℓ, ∃ j, (o j)⁻¹ * g ∈ D.cube (spot m)
  close : ∀ g ∈ C.cube ℓ, ∀ h ∈ C.cube ℓ,
    ‖coord q x m C g - coord q x m C h‖ ≤ δ →
    ∃ a, a*g ∈ D.cube (spot m) ∧ a*h ∈ D.cube (spot m) ∧
      ‖coord q x m D (a*g) - coord q x m D (a*h)‖ ≤ α

variable (q : Gears) (x : Chip) {ε η α : ℝ}

private lemma price (hp : 0 < η) (hb : (1+η)^2 ≤ 1+ε)
    (m : Micro) {n : ℕ} {ℓ : ℝ} (hl : 0 < ℓ)
    (h : n * spot m ^ q.g ≤ (1+η) * ℓ ^ q.g) :
    n * ((1+η) * factor q x m (spot m)) ≤ (1+ε) * factor q x m ℓ := by
  unfold factor
  let s := q.density x m * q.haar
  have : 0 < s := by unfold s; positivity
  calc
    _ = (1+η) * (n * spot m ^ q.g) * s := by unfold s; ring
    _ ≤ (1+η) * ((1+η)*ℓ ^ q.g) * s := by gcongr
    _ = (1+η)^2 * (q.density x m * (q.haar * ℓ ^ q.g)) := by unfold s; ring
    _ ≤ _ := by gcongr

variable [TopologicalSpace H] [IsTopologicalGroup H] {C D : CubeChart H q.g}

public theorem windows (k : C.Coupled D) (hp : 0 < η) (hb : (1+η)^2 ≤ 1+ε) (ha : 0 < α) :
    ∃ δ > 0, ∀ᶠ m in comap Micro.M atTop,
      ∀ ℓ, Wide x m ℓ → Window q x C D m ℓ ε η δ α := by
  obtain ⟨B,hB,lip⟩ := k.lip
  have mul : Tendsto (fun z : H × H => z.1⁻¹ * z.2) (𝓝 (1,1)) (𝓝 1) := by
    have cm : Continuous fun z : H × H => z.1⁻¹ * z.2 := by fun_prop
    simpa using cm.tendsto ((1 : H),(1 : H))
  have near := k.exterior.near_prod_cube ((mul.eventually
    (lip.and k.interior.test)).and (k.exterior.displacement 2 (by norm_num)))
  refine ⟨α / (2*B),by positivity,?_⟩
  apply all_big
  intro I U m hm
  apply uniformWide
  intro ℓ hw
  have t := (side_small hm x hw).mono_right nhdsWithin_le_nhds
  have tiny := (narrow_small hm (.of_forall fun i => spot_side (m i))).mono_right nhdsWithin_le_nhds
  have ht : Tendsto (fun i => spot (m i) / ℓ i) U.f (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr (fun r hr => ?_)
    simp only [dist_zero_right,Real.norm_eq_abs]
    growth unfold [spot] [hm.scale,margins hm x hw,hr]
  have pave := CubeChart.pave_cover k.exterior k.interior k.shape ℓ (fun i => spot (m i))
    (hw.mono fun i h => ⟨h.pos,(spot_side _).pos⟩) t ht hp
  have big : ∀ᶠ i in U.f, α ≤ scale q x (m i) * (spot (m i) / 2) := by
    growth unfold [spot,scale] [hm.scale,hm.gain,hm.scan q x,ha]
  filter_upwards [hw,tiny.eventually k.interior.bound,pave,big,
    (t.prodMk_nhds t).eventually near] with i w rad pave big near
  have hs := scale_pos q x (m i)
  constructor
  · intro g hg
    rw [coord,norm_smul,Real.norm_eq_abs,abs_of_pos hs,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (rad g hg) hs.le
  · obtain ⟨n,o,cost,covers⟩ := pave
    exact ⟨n,o,price q x hp hb _ w.pos cost,covers⟩
  · intro g hg h hh e
    obtain ⟨⟨f,test⟩,d,_⟩ := near h hh g hg
    have z : scale q x (m i) * ‖D.coord (h⁻¹*g)‖ ≤ α := by
      have u := mul_le_mul_of_nonneg_left (f.trans (mul_le_mul_of_nonneg_left d hB.le)) hs.le
      rw [norm_sub_rev,norm_coord_sub,le_div_iff₀ (by positivity)] at e
      linarith
    refine ⟨h⁻¹,test _ ((mul_le_mul_iff_right₀ hs).mp (z.trans big)),?_,?_⟩
    · rw [inv_mul_cancel]
      exact k.interior.one_mem (spot_side _).pos.le
    · rw [inv_mul_cancel,norm_coord_sub,k.interior.coord_one,sub_zero]
      exact z

end
end OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid
