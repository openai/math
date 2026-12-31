module

public import OAI.NumberTheory.Langlands.Study.StudyWittOps
public import OAI.NumberTheory.Langlands.Study.StudyWittModule
public import OAI.NumberTheory.Langlands.BLine.LineBasic
public import OAI.ArithmeticGeometry.Langlands.AinfBoxDefs

/-!
# Regular Witt functions are continuous modulo rectangles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Study

open ArithmeticGeometry.Langlands Langlands

open Langlands.BLine Filter Topology

theorem RegOn.continuousAt_pt {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    {S : Study K} {V : Set (BLine K)} {f : K → K} (h : S.RegOn V f)
    (hV : V ⊆ S.region) {z : K} (hz : pt z ∈ V) : ContinuousAt f z := by
  obtain ⟨c,hc⟩ := S.germ_tendsto_norm (hV hz) ((h.sub (regOn_const (f z))) _ hz)
  rw [cn_pt] at hc
  have hc0 := tendsto_nhds_unique (hc.mono_left (pure_le_nhds z)) (tendsto_pure_nhds _ _)
  simp only [Pi.sub_apply, sub_self, norm_zero] at hc0
  rw [hc0] at hc
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hc

open Langlands.BLine Filter Topology

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable (S : Study (Tilt p (Cp p))) (V : Set (BLine (Tilt p (Cp p))))

variable {S V} {f g : Tilt p (Cp p) → AinfC p}

theorem WRegOn.eventually_sub_mem_rect (hf : S.WRegOn V f) (hr : V ⊆ S.region)
    {z₀ : K} (hz : pt z₀ ∈ V) (n : ℕ) (d : ℚ) :
    ∀ᶠ z in 𝓝 z₀, f z - f z₀ ∈ boxRect p n d := by
  have each (i : ℕ) : ∀ᶠ z in 𝓝 z₀,
      boxBracket p d ∣ WittVector.teichmuller p ((f z - f z₀).digit i) := by
    have h := (((hf.sub (wRegOn_const (f z₀))).digit hr i).continuousAt_pt hr hz).norm
    simp only [ContinuousAt,sub_self,WittVector.zero_digit] at h

    have hp : 0 < ‖(boxTilt p d).val‖ := by
      rw [show (boxTilt p d).val = Tilt.scale p (max d 0) from rfl, Tilt.norm_scale]
      exact pRad_pos p _
    filter_upwards [h (ge_mem_nhds (show ‖(0 : K)‖ < _ from (norm_zero.trans_lt hp)))] with z h
    rw [boxBracket_eq]
    apply map_dvd
    refine ⟨⟨_,?_⟩,Subtype.ext (mul_div_cancel₀ (((f z - f z₀).digit i : K))
      (norm_pos_iff.mp hp)).symm⟩
    rw [mem_unitBall,norm_div,div_le_one hp]
    exact h
  filter_upwards [eventually_all_finset (Finset.range n) |>.mpr (fun i _ ↦ each i)] with z hz
  have h := (f z - f z₀).dvd_sub_sum n
  rw [boxRect, boxPair]
  have key {I : Ideal A} {x y : A} (h : x - y ∈ I) (hy : y ∈ I) : x ∈ I := by
    simpa using add_mem h hy
  exact key
    (Ideal.mem_of_dvd _ h (Ideal.subset_span (Set.mem_insert ..)))
    (sum_mem (fun i hi ↦ Ideal.mul_mem_right _ _
      (Ideal.mem_of_dvd _ (hz i hi) (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))))

theorem MRegOn.eventually_sub_mem_rect {M : Type*} [AddCommGroup M] [Module A M]
    {f : K → M} (hf : S.MRegOn V f) (hr : V ⊆ S.region)
    {z₀ : K} (hz : pt z₀ ∈ V) (n : ℕ) (d : ℚ) :
    ∀ᶠ z in 𝓝 z₀, f z - f z₀ ∈ boxRect p n d • (⊤ : Submodule A M) := by
  induction hf with
  | atom hw m =>
    filter_upwards [hw.eventually_sub_mem_rect hr hz n d] with z h
    rw [← sub_smul]
    exact Submodule.smul_mem_smul h trivial
  | add _ _ i j =>
    filter_upwards [i,j] with z h h'
    rw [add_sub_add_comm]
    exact add_mem h h'
  | congr _ he i =>
    specialize he _ hz
    rw [cn_pt] at he
    filter_upwards [he,i] with z hz hi
    rwa [← hz,← he.self_of_nhds]

end OAI.NumberTheory.Langlands.Study
