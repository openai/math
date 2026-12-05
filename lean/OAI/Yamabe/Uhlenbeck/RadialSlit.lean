module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue

namespace OAI

/-!
# Smooth removal of a slit of codimension at least two under derivative bounds

Used in radial gauge about a center away from the puncture.
-/

noncomputable section
namespace Yamabe.Uhlenbeck.RadialGauge.Slit

open Set Filter Metric
open scoped Topology ContDiff

universe v
variable {E F : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Module

omit [FiniteDimensional ℝ E] in
private theorem dense_pair_compl (hd : 3 ≤ finrank ℝ E) (x z : E) :
    Dense ((Submodule.span ℝ {x, z} : Set E)ᶜ) := by
  classical
  intro a
  rw [closure_compl]
  intro h
  have eq := (Submodule.span ℝ {x, z}).eq_top_of_nonempty_interior' ⟨a, h⟩
  have lo := finrank_span_le_card (R := ℝ) ({x, z} : Set E)
  rw [eq, finrank_top, toFinset_insert, toFinset_singleton] at lo
  have := Finset.card_insert_le x ({z} : Finset E)
  rw [Finset.card_singleton] at this
  omega

variable {s k : Set E} {u : E}
section
omit [FiniteDimensional ℝ E]

/-- From any point off the slit, a dense set of segments miss the slit. -/
public theorem segment_dense (hd : 3 ≤ finrank ℝ E)
    (hk : k ⊆ (Submodule.span ℝ {u} : Set E))
    (hs : IsOpen s) (cv : Convex ℝ s) {x : E} (hx : x ∈ s \ k) :
    s ⊆ closure {y ∈ s \ k | segment ℝ x y ⊆ s \ k} := by
  let U := Submodule.span ℝ {x, u}
  have sub : k ⊆ (U : Set E) :=
    hk.trans (Submodule.span_mono <| singleton_subset_iff.mpr (mem_insert_of_mem x rfl))
  have xm : x ∈ U := Submodule.subset_span (mem_insert x _)
  have h : s ∩ (U : Set E)ᶜ ⊆ {y ∈ s \ k | segment ℝ x y ⊆ s \ k} := by
    rintro y ⟨hy, yn⟩
    refine ⟨⟨hy, mt (@sub _) yn⟩, subset_sdiff.mpr ⟨cv.segment_subset hx.1 hy, disjoint_left.mpr ?_⟩⟩
    rintro _ ⟨a, b, _, _, hab, rfl⟩ hk'
    rcases eq_or_ne b 0 with rfl | bn
    · rw [add_zero] at hab
      rw [hab, one_smul, zero_smul, add_zero] at hk'
      exact hx.2 hk'
    · have := U.sub_mem (sub hk') (U.smul_mem a xm)
      rw [add_sub_cancel_left, U.smul_mem_iff bn] at this
      exact yn this
  exact fun z hz => closure_mono h (hs.inter_closure ⟨hz, dense_pair_compl hd x u z⟩)

private theorem subset_closure_sdiff (hd : 3 ≤ finrank ℝ E)
    (hk : k ⊆ (Submodule.span ℝ {u} : Set E))
    (hs : IsOpen s) : s ⊆ closure (s \ k) := by
  have hk' : Dense kᶜ := Dense.mono (compl_subset_compl.mpr hk)
    (by simpa using dense_pair_compl hd u u)
  exact fun x hx => hs.inter_closure ⟨hx, hk' x⟩

open scoped NNReal

omit [FiniteDimensional ℝ F] in
private theorem lipschitz (hd : 3 ≤ finrank ℝ E)
    (hk : k ⊆ (Submodule.span ℝ {u} : Set E))
    (hs : IsOpen s) (cv : Convex ℝ s)
    {f : E → F} {f' : E → E →L[ℝ] F} {C : ℝ≥0}
    (hf : ∀ x ∈ s \ k, HasFDerivAt f (f' x) x)
    (hb : ∀ x ∈ s \ k, ‖f' x‖ ≤ C) :
    LipschitzOnWith C f (s \ k) := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro y hy x hx
  refine ContinuousWithinAt.closure_le
    (f := fun z => ‖f z - f x‖) (g := fun z => (C : ℝ) * ‖z - x‖)
    (segment_dense hd hk hs cv hx hy.1)
    (((hf _ hy).continuousAt.sub continuousAt_const).norm.continuousWithinAt)
    (by fun_prop) ?_
  rintro z ⟨_, hz⟩
  exact (convex_segment x z).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun a ha => (hf _ (hz ha)).hasFDerivWithinAt) (fun a ha => hb _ (hz ha))
    (left_mem_segment ℝ x z) (right_mem_segment ℝ x z)

omit [FiniteDimensional ℝ F] in
private theorem deriv (hd : 3 ≤ finrank ℝ E)
    (hk : k ⊆ (Submodule.span ℝ {u} : Set E))
    (hs : IsOpen s)
    {f : E → F} {f' : E → E →L[ℝ] F}
    (hc : Continuous f) (hc' : Continuous f')
    (hf : ∀ x ∈ s \ k, HasFDerivAt f (f' x) x) :
    ∀ x ∈ s, HasFDerivAt f (f' x) x := by
  intro x hx
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hs.mem_nhds hx) (hc'.continuousAt (ball_mem_nhds (f' x) hε)))
  have lip : LipschitzOnWith ⟨ε, hε.le⟩ (f - ⇑(f' x)) (ball x r \ k) := by
    refine lipschitz hd hk isOpen_ball (convex_ball x r)
      (fun y hy => (hf y ⟨(h hy.1).1, hy.2⟩).sub (f' x).hasFDerivAt)
      (fun y hy => ?_)
    rw [← dist_eq_norm]
    exact ((h hy.1).2 : dist (f' y) (f' x) < ε).le
  have lip' := (lip.closure (hc.sub (f' x).continuous).continuousOn).mono
    (subset_closure_sdiff hd hk isOpen_ball)
  filter_upwards [ball_mem_nhds x hr] with y hy
  rw [map_sub, sub_sub_sub_comm]
  exact (lipschitzOnWith_iff_norm_sub_le.mp lip') hy (mem_ball_self hr)

private theorem continuous_extension (hd : 3 ≤ finrank ℝ E)
    (hk : k ⊆ (Submodule.span ℝ {u} : Set E))
    (hs : IsOpen s) (cv : Convex ℝ s)
    (op : IsOpen (s \ k))
    {f : E → F} (hf : ContDiffOn ℝ ∞ f (s \ k))
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ x ∈ s \ k, ‖iteratedFDeriv ℝ n f x‖ ≤ C) :
    ∃ g, Continuous g ∧ EqOn f g (s \ k) := by
  obtain ⟨C, hC⟩ := hb 1
  simp only [norm_iteratedFDeriv_one] at hC
  have lip := lipschitz hd hk hs cv
    (fun x hx => (((hf.differentiableOn (by decide)) x hx).differentiableAt
      (op.mem_nhds hx)).hasFDerivAt)
    (C := C.toNNReal)
    (fun x hx => (hC x hx).trans (Real.le_coe_toNNReal C))
  obtain ⟨g, lg, fg⟩ := lip.extend_finite_dimension
  exact ⟨g, lg.continuous, fg⟩

end

private theorem smooth (hd : 3 ≤ finrank ℝ E)
    (hk : k ⊆ (Submodule.span ℝ {u} : Set E))
    (hs : IsOpen s) (cv : Convex ℝ s)
    (op : IsOpen (s \ k))
    {f : E → F} (hf : ContDiffOn ℝ ∞ f (s \ k))
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ x ∈ s \ k, ‖iteratedFDeriv ℝ n f x‖ ≤ C)
    {g : E → F} (gc : Continuous g) (fg : EqOn f g (s \ k)) :
    ContDiffOn ℝ ∞ g s := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F with
  | zero => simpa [contDiffOn_zero] using (gc.continuousOn (s := s))
  | succ n ih =>
    have h' : ContDiffOn ℝ ∞ (fderiv ℝ f) (s \ k) := hf.fderiv_of_isOpen op (by simp)
    have b' : ∀ n : ℕ, ∃ C : ℝ,
        ∀ x ∈ s \ k, ‖iteratedFDeriv ℝ n (fderiv ℝ f) x‖ ≤ C := fun m => by
      simpa only [norm_iteratedFDeriv_fderiv] using hb (m + 1)
    obtain ⟨dg, cdg, eq⟩ := continuous_extension hd hk hs cv op h' b'
    have fd := deriv hd hk hs gc cdg (by
      intro x hx
      rw [← eq hx]
      apply ((((hf.differentiableOn (by decide)) x hx).differentiableAt
        (op.mem_nhds hx)).hasFDerivAt).congr_of_eventuallyEq
      exact (op.eventually_mem hx).mono (fun y hy => (fg hy).symm))

    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    exact ⟨fun x hx => (fd x hx).differentiableAt.differentiableWithinAt,
      by simp, (ih h' b' cdg eq).congr (fun x hx => (fd x hx).fderiv)⟩

public theorem extends_smooth (hd : 3 ≤ finrank ℝ E)
    (hk : k ⊆ (Submodule.span ℝ {u} : Set E))
    (hs : IsOpen s) (cv : Convex ℝ s)
    (op : IsOpen (s \ k))
    {f : E → F} (hf : ContDiffOn ℝ ∞ f (s \ k))
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ x ∈ s \ k, ‖iteratedFDeriv ℝ n f x‖ ≤ C) :
    ∃ g, ContDiffOn ℝ ∞ g s ∧ EqOn f g (s \ k) := by
  obtain ⟨g, cg, fg⟩ := continuous_extension hd hk hs cv op hf hb
  exact ⟨g, smooth hd hk hs cv op hf hb cg fg, fg⟩

omit [FiniteDimensional ℝ E] in
private theorem exists_slit (hs : IsOpen s) (cv : Convex ℝ s)
    {c : E} (hc : c ∈ s) (hn : c ≠ 0) :
    ∃ k ⊆ (Submodule.span ℝ {c} : Set E), 0 ∈ k ∧ c ∈ s \ k ∧ IsOpen (s \ k) ∧
      StarConvex ℝ c (s \ k) := by
  let k := {x : E | 0 ∈ segment ℝ c x}
  refine ⟨k, ?_, right_mem_segment ℝ c 0, ⟨hc, by simpa [k] using Ne.symm hn⟩,
    hs.sdiff ?_, ?_⟩
  · rintro x ⟨a, b, _, _, hab, he⟩
    rcases eq_or_ne b 0 with rfl | bn
    · rw [add_zero] at hab
      rw [hab, one_smul, zero_smul, add_zero] at he
      exact (hn he).elim
    · apply (Submodule.smul_mem_iff _ bn).mp
      rw [eq_neg_of_add_eq_zero_right he]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))

  · have eq : k = Prod.fst '' {p : E × unitInterval |
        (1 - (p.2 : ℝ)) • c + (p.2 : ℝ) • p.1 = 0} := by
      ext x
      simp [k, segment_eq_image, Subtype.exists]
    rw [eq]
    exact isClosedMap_fst_of_compactSpace _ (isClosed_eq (by fun_prop) continuous_const)
  · rw [starConvex_iff_segment_subset]
    rintro y ⟨hy, ny⟩ z hz
    exact ⟨cv.segment_subset hc hy hz, fun h =>
      ny ((convex_segment c y).segment_subset (left_mem_segment ℝ c y) hz h)⟩

omit [FiniteDimensional ℝ E] in
/-- A two-slit open cover of a punctured ball. -/
public theorem cover (hd : 3 ≤ finrank ℝ E)
    (hs : IsOpen s) (cv : Convex ℝ s) (ne : s.Nonempty) :
    ∃ (c z : E) (k t : Set E), k ⊆ (Submodule.span ℝ {c} : Set E) ∧
      (s \ k) ∪ t = s \ {0} ∧ z ∈ s \ k ∧
      c ∈ s \ k ∧ IsOpen (s \ k) ∧ StarConvex ℝ c (s \ k) ∧
      z ∈ t ∧ IsOpen t ∧ StarConvex ℝ z t := by
  have d (x : E) : Dense ((Submodule.span ℝ {x} : Set E)ᶜ) := by
    simpa using dense_pair_compl hd x x
  obtain ⟨c, nc, hc⟩ := (d 0).exists_mem_open hs ne
  obtain ⟨z, nz, hz⟩ := (d c).exists_mem_open hs ne
  obtain ⟨k, sk, zk, ck, ok, ck'⟩ := exists_slit hs cv hc (by
    rintro rfl
    exact nc (Submodule.zero_mem _))
  obtain ⟨l, sl, zl, cl, ol, cl'⟩ := exists_slit hs cv hz (by
    rintro rfl
    exact nz (Submodule.zero_mem _))
  have e : k ∩ l = {0} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨zk, zl⟩)
    rintro x ⟨h, h'⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (sl h')
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact (nz ((Submodule.smul_mem_iff _ ha).mp (sk h))).elim
  refine ⟨c, z, k, s \ l, sk, ?_, ⟨hz, fun h => nz (sk h)⟩, ck, ok, ck', cl, ol, cl'⟩
  rw [← e, sdiff_inter]

end Yamabe.Uhlenbeck.RadialGauge.Slit

end

end OAI
