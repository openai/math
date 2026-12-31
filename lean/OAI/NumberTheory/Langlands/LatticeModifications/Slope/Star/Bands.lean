module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slope.Geometry
public import OAI.NumberTheory.Langlands.BLine.Box
public import OAI.NumberTheory.Langlands.BLine.LineBasic

/-!
# Star bands and harmonic interpolation

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Slope.Star

open Set Filter Topology

variable {K ι : Type} [NontriviallyNormedField K] (s : Star K ι)

def band (w : ℝ) : Set (BLine K) :=
  {x | x 0 ≤ Real.exp w ∧ ∀ i, Real.exp (-w) ≤ x (s.hole i)}

lemma center_band [IsUltrametricDist K] {w} (hw : 0 ≤ w) : BLine.pt s.o ∈ s.band w := by
  simp only [band, mem_ofPred_eq, BLine.pt_apply, sub_zero, dist_eq_norm, s.away]
  exact ⟨s.center.trans (Real.one_le_exp_iff.mpr hw),
    fun _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)⟩

lemma twice : s.t < 2*s.t := by linarith [s.pos]

lemma strict_neg : ∃ z : K, ‖z‖ = Real.exp (-s.t) := by
  obtain ⟨z, hz⟩ := s.strict
  exact ⟨z⁻¹, by rw [norm_inv, hz, Real.exp_neg]⟩

lemma strict_twice : ∃ z : K, ‖z‖ = Real.exp (2*s.t) := by
  obtain ⟨z, hz⟩ := s.strict
  exact ⟨z*z, by rw [norm_mul, hz, two_mul, Real.exp_add]⟩

def disk (i : ι) : BLine.Disk K :=
  ⟨s.hole i, Real.exp (-(2*s.t)), Real.exp_pos _, by
    obtain ⟨z, hz⟩ := s.strict_twice
    exact ⟨z⁻¹, by rw [norm_inv, hz, Real.exp_neg]⟩⟩

variable [Fintype ι]

open Classical in
def box : BLine.Box K where
  outer := ⟨0, Real.exp (2*s.t), Real.exp_pos _, s.strict_twice⟩
  holes := Finset.univ.image s.disk
  inside := by
    intro d hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    simp only [disk, dist_zero_right]
    exact ⟨(s.inside i).trans (Real.one_le_exp_iff.mpr (by linarith [s.pos])),
      Real.exp_le_exp.mpr (by linarith [s.pos])⟩
  sep := by
    intro d hd e he h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    have ne : i ≠ j := fun e => h (congrArg _ e)
    simp only [disk, dist_eq_norm, s.sep ne]
    exact Real.exp_le_one_iff.mpr (by linarith [s.pos])

lemma box_set : s.box.set = s.band (2*s.t) := by
  classical
  ext; simp [box, BLine.Box.set, band, disk]

lemma thick {w} {x : BLine K} (h : x 0 < Real.exp w) (h' : ∀ i, Real.exp (-w) < x (s.hole i)) :
    x ∈ interior (s.band w) := by
  rw [mem_interior_iff_mem_nhds]
  have a : ∀ᶠ y : BLine K in 𝓝 x, y 0 ≤ Real.exp w :=
    (BLine.continuous_eval 0).continuousAt (ge_mem_nhds h)
  exact a.and (eventually_all.mpr (fun i => (BLine.continuous_eval _).continuousAt
    (le_mem_nhds (h' i))))

omit [Fintype ι] in
lemma closed (w) : IsClosed (s.band w) := by
  have : s.band w = {x : BLine K | x 0 ≤ Real.exp w} ∩
      ⋂ i, {x : BLine K | Real.exp (-w) ≤ x (s.hole i)} := by ext; simp [band]
  rw [this]
  exact (isClosed_le (BLine.continuous_eval _) continuous_const).inter
    (isClosed_iInter fun i => isClosed_le continuous_const (BLine.continuous_eval _))

lemma thin : s.band s.t ⊆ interior s.box.set := by
  rw [s.box_set]
  intro x hx
  exact s.thick (hx.1.trans_lt (Real.exp_lt_exp.mpr s.twice))
    (fun i => (Real.exp_lt_exp.mpr (neg_lt_neg s.twice)).trans_le (hx.2 i))

lemma edge {X : Type} [TopologicalSpace X] {f : X → BLine K} (cf : Continuous f) {x : X}
    (hx : x ∈ frontier (f ⁻¹' s.band s.t)) :
    f x 0 = Real.exp s.t ∨ ∃ i, f x (s.hole i) = Real.exp (-s.t) := by
  have he : f x ∈ s.band s.t := ((s.closed _).preimage cf).frontier_subset hx
  by_contra! h
  have hi := s.thick (he.1.lt_of_ne h.1) (fun i => (he.2 i).lt_of_ne (Ne.symm (h.2 i)))
  exact hx.2 (mem_interior_iff_mem_nhds.mpr (cf.continuousAt (mem_interior_iff_mem_nhds.mp hi)))

def mean (u : ℝ) (v : ι → ℝ) := (u + ∑ i, v i) / (1 + Fintype.card ι : ℝ)

lemma mean_mul (u : ℝ) (v : ι → ℝ) :
    (1 + Fintype.card ι : ℝ) * mean u v = u + ∑ i, v i :=
  mul_div_cancel₀ _ (by positivity)

def interp (u : ℝ) (v : ι → ℝ) (z : K) :=
  mean u v + ∑ i, ((mean u v - v i) / s.t) * Real.log ‖z - s.hole i‖

variable (u : ℝ) (v : ι → ℝ)

lemma interp_center : s.interp u v s.o = mean u v := by simp [interp, s.away]

variable [IsUltrametricDist K]

lemma interp_outer {z : K} (hz : ‖z‖ = Real.exp s.t) : s.interp u v z = u := by
  have h i : ‖z - s.hole i‖ = Real.exp s.t :=
    ueq (by simpa using (s.inside i).trans_lt (Real.one_lt_exp_iff.mpr s.pos)) hz
  simp only [interp, h, Real.log_exp, div_mul_cancel₀ _ s.pos.ne', Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith only [mean_mul u v]

lemma interp_inner {z : K} {i} (hz : ‖z - s.hole i‖ = Real.exp (-s.t)) :
    s.interp u v z = v i := by
  unfold interp
  rw [Finset.sum_eq_single i]
  · rw [hz, Real.log_exp, mul_neg, div_mul_cancel₀ _ s.pos.ne']; ring
  · intro j _ hj
    have h : ‖z - s.hole j‖ = 1 := by
      refine ueq ?_ (s.sep hj.symm)
      simpa [hz] using Real.exp_lt_one_iff.mpr (neg_neg_of_pos s.pos)
    simp [h]
  · simp

lemma center_box : BLine.pt s.o ∈ s.box.set :=
  interior_subset (s.thin (s.center_band s.pos.le))

lemma pt_wide {z} (hz : BLine.pt z ∈ s.box.set) : s.Wide z := by
  rw [s.box_set] at hz
  simpa [band, BLine.pt_apply, dist_eq_norm, Wide] using hz

end OAI.NumberTheory.Langlands.LatticeModifications.Slope.Star
