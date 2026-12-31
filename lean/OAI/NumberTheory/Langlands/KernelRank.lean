module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Sec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Laws

/-! Extension of kernel rank rules to the noncompact profile space. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter Topology

namespace LProfile

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

variable (P Q : LProfile G) (T : ℝ)

lemma trunc_apply (z : TimeGroup G) :
    P.trunc T z = if |z.1.toAdd| < T then P z else 0 := by
  rw [trunc_coe, Set.indicator_apply]
  simp

@[simp] lemma trunc_add : (P + Q).trunc T = P.trunc T + Q.trunc T := by
  ext z; by_cases h : |z.1.toAdd| < T <;> simp [trunc_apply, h]

@[simp] lemma trunc_sup : (P ⊔ Q).trunc T = P.trunc T ⊔ Q.trunc T := by
  ext z; by_cases h : |z.1.toAdd| < T <;> simp [trunc_apply, h]

lemma trunc_rev : P.rev.trunc T = ((P.trunc T).weight 1).check := by
  ext z; by_cases h : |z.1.toAdd| < T <;> simp [trunc_apply, h]

def clip : LProfile G := ofProfile (P.trunc T) (P.trunc_lower T)

lemma clip_apply (z : TimeGroup G) :
    P.clip T z = if |z.1.toAdd| < T then P z else 0 := P.trunc_apply T z

lemma clip_le : P.clip T ≤ P := P.trunc_le T

@[simp] lemma clip_add : (P + Q).clip T = P.clip T + Q.clip T := by
  ext z; by_cases h : |z.1.toAdd| < T <;> simp [clip_apply,h]

lemma clip_rev : P.rev.clip T = (P.clip T).rev := by
  ext z; by_cases h : |z.1.toAdd| < T <;> simp [clip_apply,h]

lemma tendsto_mass_clip : Tendsto (fun T => (P.clip T).mass) atTop (𝓝 P.mass) :=
  P.tendsto_mass_trunc

lemma tendsto_moment_clip : Tendsto (fun T => (P.clip T).moment) atTop (𝓝 P.moment) := by
  simpa only [clip_rev, mass_rev] using P.rev.tendsto_mass_clip

lemma tendsto_moment_trunc : Tendsto (fun T => (P.trunc T).moment) atTop (𝓝 P.moment) :=
  P.tendsto_moment_clip

instance : IsOrderedAddMonoid (LProfile G) where
  add_le_add_left _ _ h _ z := add_le_add_left (h z) _

lemma mass_sup_add_mass_inf :
    (P ⊔ Q).mass + (P ⊓ Q).mass = P.mass + Q.mass := by
  have he : P ⊔ Q + (P ⊓ Q) = P + Q := by
    ext z; exact max_add_min ..
  rw [← mass_add, ← mass_add, he]

end LProfile

namespace FundamentalCurve.VTape

open ArithmeticIntersections

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
variable [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [Arith.Coherent R]
variable (t : VTape R G) (ht : t.k.RankLaws) {w : ℝ} (hw : 0 ≤ w) (P Q : LProfile G)
include ht hw

omit [Arith.Coherent R] in
private lemma ker_anti : Antitone (t.k.ker w) := by
  intro p q h
  have := ht.ker_sup hw q p
  rwa [sup_eq_left.mpr h, eq_comm, inf_eq_left] at this

lemma tendsto_ker :
    Tendsto (fun T => t.k.ker w (P.trunc T)) atTop (𝓝 (t.kernel w P)) :=
  letI := RankMetric.infConvergenceClass (t.k.T w).Cut
  tendsto_atTop_iInf ((t.ker_anti ht hw).comp_monotone P.trunc_mono)

lemma rk_kernel :
    rk (t.kernel w P) = t.k.mult * max (w - P.mass) 0 := by
  have h := (continuous_rk.tendsto _).comp (t.tendsto_ker ht hw P)
  simp only [Function.comp_def, ht.rk_ker hw] at h
  exact tendsto_nhds_unique h
    (tendsto_const_nhds.mul ((tendsto_const_nhds.sub P.tendsto_mass_trunc).max tendsto_const_nhds))

lemma kernel_sup : t.kernel w (P ⊔ Q) = t.kernel w P ⊓ t.kernel w Q := by
  simp only [kernel, LProfile.trunc_sup, ht.ker_sup hw, iInf_inf_eq]

lemma kernel_anti : Antitone (t.kernel w) := by
  intro p q h
  have := t.kernel_sup ht hw q p
  rwa [sup_eq_left.mpr h, eq_comm, inf_eq_left] at this

lemma kernel_inf (h : (P ⊔ Q).mass ≤ w) :
    t.kernel w (P ⊓ Q) = t.kernel w P ⊔ t.kernel w Q := by
  refine (eq_of_le_of_rk_ge (sup_le (t.kernel_anti ht hw inf_le_left)
    (t.kernel_anti ht hw inf_le_right)) ?_).symm
  have h' (F : LProfile G) (hF : F ≤ P ⊔ Q) :
      rk (t.kernel w F) = t.k.mult * (w - F.mass) := by
    rw [t.rk_kernel ht hw,
      max_eq_left (sub_nonneg.mpr ((LProfile.mass_mono hF).trans h))]
  rw [h' _ (inf_le_left.trans le_sup_left)]
  have he := rk_sup_add_rk_inf (t.kernel w P) (t.kernel w Q)
  rw [← t.kernel_sup ht hw, h' _ le_rfl, h' _ le_sup_left, h' _ le_sup_right] at he
  apply le_of_eq
  linear_combination -he - t.k.mult * (P.mass_sup_add_mass_inf Q)

lemma kernel_zero : t.kernel w 0 = ⊤ := by
  apply eq_of_le_of_rk_ge le_top
  rw [t.rk_kernel ht hw, LProfile.mass_zero, sub_zero, max_eq_left hw, Sb.rk_top]
  exact (ht.source.rank hw).le

lemma kernel_bot (h : w ≤ P.mass) : t.kernel w P = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [t.rk_kernel ht hw, max_eq_right (sub_nonpos.mpr h), mul_zero, rk_bot]

lemma kernel_ofProfile (p : Profile G) (hp : LowerSemicontinuous p) :
    t.kernel w (LProfile.ofProfile p hp) = t.k.ker w p := by
  symm
  apply eq_of_le_of_rk_ge
  · refine le_iInf fun T => t.ker_anti ht hw ?_
    exact (LProfile.ofProfile p hp).trunc_le T
  · rw [t.rk_kernel ht hw, ht.rk_ker hw]
    exact le_rfl

lemma tendsto_kernel {ι : Type*} {l : Filter ι} {F : ι → LProfile G}
    (hm : Tendsto (fun i => (F i).mass) l (𝓝 P.mass))
    (hc : ∀ᶠ i in l, F i ≤ P ∨ P ≤ F i) :
    Tendsto (fun i => t.kernel w (F i)) l (𝓝 (t.kernel w P)) := by
  have h : Tendsto (fun i => rk (t.kernel w (F i))) l (𝓝 (rk (t.kernel w P))) := by
    simp_rw [t.rk_kernel ht hw]
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.sub hm).max tendsto_const_nhds)
  have h' := h.dist (tendsto_const_nhds (x := rk (t.kernel w P)))
  rw [dist_self] at h'
  refine tendsto_iff_dist_tendsto_zero.mpr (h'.congr' ?_)
  filter_upwards [hc] with i hi
  rcases hi with hi|hi
  · have hle := t.kernel_anti ht hw hi
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (rk_mono hle)), dist_comm,
      dist_eq_rdist, rdist_of_le hle]
  · have hle := t.kernel_anti ht hw hi
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (rk_mono hle)),
      dist_eq_rdist, rdist_of_le hle]

end FundamentalCurve.VTape
end OAI.NumberTheory.Langlands
