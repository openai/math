module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stucco
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth
import OAI.NumberTheory.Langlands.CubeChart.Splice.SpliceBlur

/-!
# Resolution separation: the arch factor
-/

public section

namespace OAI.NumberTheory.Langlands

open Set Filter _root_.Topology
open scoped Pointwise

variable {I : Type*}

lemma CubeChart.branches_cost {H : Type} {d} (C : CubeChart H d) {l : Filter I}
    {f b : I → ℝ} (hf : ∀ i, 0 < f i) (hb : ∀ i, 0 < b i)
    (hr : Tendsto (fun i => f i / b i) l (𝓝 0)) :
    Tendsto (fun i => (branches d (f i) (b i) : ℝ) * C.mass (f i) / C.mass (b i)) l (𝓝 1) := by
  have hi : Tendsto (fun i => b i / f i) l atTop := by
    simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hr,
      Eventually.of_forall fun i => div_pos (hf i) (hb i)⟩)
  have h := (tendsto_nat_floor_div_atTop.comp hi).pow d
  rw [one_pow] at h
  apply h.congr'
  filter_upwards [(tendsto_nat_floor_atTop.comp hi).eventually (eventually_ge_atTop 1)] with i h
  simp only [Function.comp_apply] at h
  simp only [Function.comp_apply, branches, stride, max_eq_right h, Nat.cast_pow, mass, div_pow]
  have := C.pos
  have := hf i
  have := hb i
  field_simp

namespace LatticeModifications

variable {U : UFrame I} {x y : Chip} {m n : I → Micro}
open CubeChart.Splice

lemma Slimmer.swivel (h : Slimmer U x m y n) (hm : BigMicro U m) (hn : BigMicro U n)
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {d : ℕ} {D C : CubeChart H d} (ok : C.Local)
    (fits : ∃ B > 0, ∀ᶠ z in 𝓝[>] 0, D.cube z ⊆ C.cube (B*z)) :
    ∀ᶠ i in U.f, ∀ a ∈ D.cube (x.side (m i)), ∀ b ∈ D.cube (x.side (m i)),
      ∀ g ∈ C.cube (y.side (n i)), a * (b⁻¹ * g) ∈ C.cube (y.rim (n i)) := by
  obtain ⟨B,hB,fit⟩ := fits
  have ta := hm.side_small x
  have tb := small_mul hB tendsto_const_nhds ta
  have tg := hn.side_small y
  have t2 := small_add tg (small_mul two_pos tendsto_const_nhds tb)
  unfold Slimmer at h
  have slim : ∀ᶠ i in U.f, 4 * B * x.side (m i) ≤ y.side (n i) * y.eta (n i) := by
    filter_upwards [(h.const_mul (4 * B)).eventually (ge_mem_nhds
      (show 4 * B * 0 < 1 by simp))] with i hi
    apply (div_le_one (by positivity)).mp
    rw [mul_div_assoc]
    exact hi
  filter_upwards [slim, ta.eventually fit, ok.recenter tg tb, ok.recenter t2 tb]
    with i hi hc h1 h2 a ha b hb g hg
  refine C.cube_mono ?_ (h2.1 (mul_mem_mul (Or.inl (hc ha))
    (h1.1 (mul_mem_mul (Or.inr (inv_mem_inv.mpr (hc hb))) hg))))
  unfold Chip.rim
  linarith

end LatticeModifications


private theorem CubeChart.crossing {H : Type} {d} [Group H] [TopologicalSpace H]
    {X Y D : CubeChart H d} (hx : X.Coupled D) (hy : Y.Coupled D) :
    ∃ B > 0, ∀ᶠ z in 𝓝[>] 0, X.cube z ⊆ Y.cube (B*z) := by
  obtain ⟨A,a,ha⟩ := hx.lip
  obtain ⟨L,_,C,c,hC⟩ := hy.shape
  let M := L.toContinuousLinearEquiv.toContinuousLinearMap
  have h : ∀ᶠ g in 𝓝 1, ‖Y.coord g‖ ≤ (C + ‖M‖) * ‖D.coord g‖ := by
    filter_upwards [hC,hy.interior.tendsto_coord.norm.eventually
      (ge_mem_nhds (show ‖(0 : Fin d → ℝ)‖ < 1 by simp))]
      with g hg k
    have t : ‖L (D.coord g)‖ ≤ ‖M‖ * ‖D.coord g‖ := M.le_opNorm _
    linarith [norm_sub_norm_le (Y.coord g) (L (D.coord g)),
      mul_le_mul_of_nonneg_left k (show 0 ≤ C * ‖D.coord g‖ by positivity)]
  refine ⟨(C+‖M‖)*A, by positivity, ?_⟩
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [hx.exterior.near_cube (h.and (ha.and hy.exterior.test)), hx.exterior.bound]
    with z i j g hg
  obtain ⟨h,u,t⟩ := i _ hg
  apply t
  rw [mul_assoc, mul_div_assoc, mul_div_assoc]
  apply h.trans
  gcongr
  apply u.trans
  gcongr
  exact j _ hg

namespace LatticeModifications

theorem FieldSetup.OkLie.chartAt_embed {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    (h : S.OkLie) (i j : CubeStyle) :
    ∃ B > 0, ∀ᶠ z in 𝓝[>] 0, (S.chartAt i).cube z ⊆ (S.chartAt j).cube (B*z) :=
  CubeChart.crossing (h.coupled _) (h.coupled _)

end LatticeModifications
end OAI.NumberTheory.Langlands
