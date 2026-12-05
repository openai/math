module

public import OAI.Yamabe.Manifolds.Stokes.TimeIntegral
public import OAI.Yamabe.Manifolds.Tube.CollarOrientation
import OAI.Yamabe.Fredholm.FrameSign
import OAI.Yamabe.Manifolds.Density.Product
import OAI.Yamabe.Manifolds.Tube.Basic

namespace OAI

/-! # Stokes on a cylinder -/

public section

set_option maxSynthPendingDepth 8

open Set Filter Topology Function MeasureTheory
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds.Stokes

universe u v
venues.{u, v} Y F

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {n : ℕ} {p : Orientation Y} [CompactSpace Y] [Boundaryless Y]

lemma cyl_finrank (hy : Module.finrank ℝ F = n) :
    Module.finrank ℝ (ℝ × F) = n + 1 := by
  rw [Module.finrank_prod, Module.finrank_self, hy, Nat.add_comm]

omit [CompleteSpace V] [CompactSpace Y] [Boundaryless Y] in
private lemma int_slice (hy : Module.finrank ℝ F = n) {s : Set ℝ}
    (hm : MeasurableSet s) {η : Form (ℝ × Y) V (n + 1)}
    (hi : (Orientation.real.prod p).IntegrableForm (slab s) η) :
    (Orientation.real.prod p).integralForm (slab s) η =
      ∫ t in s, p.integralForm univ (part (contract η) t) := by
  let d := (Orientation.real.prod p).density η
  have he (t : ℝ) :
      p.density (part (contract η) t) = fun y e => d (t, y) (Density.cons e) := by
    funext y e
    simp only [d, Orientation.density, Orientation.prod, Orientation.real, Orientation.const, Fredholm.LinearOrientation.sgn_cons,
      Density.col_cons, part_eq]
    rfl
  simp only [Orientation.integralForm, he]
  exact Density.integral_slice hy hm MeasurableSet.univ (Orientation.equivOn_density _ _ _) hi

variable {ω : Form (ℝ × Y) V n}

private lemma stokes_Icc (hy : Module.finrank ℝ F = n) (hp : p.Regular)
    {a b : ℝ} (hab : a < b) (h : (Bundle.forms 1 n).SmoothSectionOn 1 ω (slab (Icc a b))) :
    (Orientation.real.prod p).integralForm (slab (Icc a b)) (exteriorDerivativeWithin ω (slab (Icc a b))) =
      p.integralForm univ (part ω b) - p.integralForm univ (part ω a) := by
  rw [← integral_contraction hy hp hab h]
  exact int_slice hy measurableSet_Icc
    ((Orientation.regular_real.prod hp).regularOn.integrableForm (cyl_finrank hy)
      (exteriorDerivative_reg h ((uniqueDiffOnLeaves_of_uniqueDiffOn (uniqueDiffOn_Icc hab)).prod uniqueDiffOnLeaves_univ))
      (isCompact_Icc.prod isCompact_univ))

lemma measurable_span (side : Side) (r : ℝ) : MeasurableSet (side.span r) := by
  cases side
  · exact measurableSet_Ioc
  · exact measurableSet_Ico
  · exact measurableSet_Ioo

variable {side : Side} {w : ℝ} {K : Set (ℝ × Y)}

omit [Space Y] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] [CompactSpace Y] in
private lemma bound_K (hK : IsCompact K) (hw : 0 < w) (hs : K ⊆ slab (side.span w)) :
    ∃ r ∈ Ioo 0 w, ∀ z ∈ K, |z.1| < r := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨r, h₁, h₂⟩ := exists_between hw
    exact ⟨r, ⟨h₁, h₂⟩, by simp⟩
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hne continuous_fst.abs.continuousOn
  obtain ⟨r, h₁, h₂⟩ := exists_between (side.abs_lt_of_mem hw (hs hz).1)
  exact ⟨r, ⟨(abs_nonneg _).trans_lt h₁, h₂⟩, fun _ hx => (hmax hx).trans_lt h₁⟩

lemma CompactForm.stokes_cyl (h : CompactForm (slab (side.span w)) K ω)
    (hy : Module.finrank ℝ F = n) (hp : p.Regular) (hw : 0 < w) :
    (Orientation.real.prod p).integralForm (slab (side.span w)) (exteriorDerivativeWithin ω (slab (side.span w))) =
      side.boundarySign • p.integralForm univ (part ω 0) := by
  obtain ⟨r, ⟨hr, hrw⟩, hbnd⟩ := bound_K h.compact hw h.subset_domain
  have main {a b : ℝ} (hab : a < b) (hs : Icc a b ⊆ side.span w)
      (hc : ∀ z ∈ K, z.1 ∈ Icc a b) :
      (Orientation.real.prod p).integralForm (slab (side.span w)) (exteriorDerivativeWithin ω (slab (side.span w))) =
        p.integralForm univ (part ω b) - p.integralForm univ (part ω a) := by
    have sub := Set.prod_mono hs (subset_refl (univ : Set Y))
    rw [h.shrink ((uniqueDiffOnLeaves_of_uniqueDiffOn (uniqueDiffOn_Icc hab)).prod uniqueDiffOnLeaves_univ) sub
      (fun z hz => ⟨hc z hz, trivial⟩) ((measurable_span _ _).prod MeasurableSet.univ)
      (measurableSet_Icc.prod MeasurableSet.univ)]
    exact stokes_Icc hy hp hab (h.smoothOn.mono sub)
  have hz (t : ℝ) (ht : t ∈ side.span w) (habs : |t| = r) :
      p.integralForm univ (part ω t) = 0 := by
    apply p.integralForm_eq_zero MeasurableSet.univ
    intro y _
    rw [part_eq, h.zero_off _ ⟨ht, trivial⟩ (fun hk => (hbnd _ hk).ne habs), Alternating.pull_zero]
  have hn : -r < 0 := neg_lt_zero.mpr hr
  have hnw : -w < -r := neg_lt_neg hrw
  have han : |-r| = r := (abs_neg _).trans (abs_of_pos hr)
  cases side with
  | neg =>
    rw [main hn (fun _ ht => ⟨hnw.trans_le ht.1, ht.2⟩)
      (fun z hk => ⟨(abs_lt.mp (hbnd z hk)).1.le, (h.subset_domain hk).1.2⟩),
      hz (-r) ⟨hnw, hn.le⟩ han, sub_zero, Side.boundarySign, one_smul]
  | pos =>
    rw [main hr (fun _ ht => ⟨ht.1, ht.2.trans_lt hrw⟩)
      (fun z hk => ⟨(h.subset_domain hk).1.1, (abs_lt.mp (hbnd z hk)).2.le⟩),
      hz r ⟨hr.le, hrw⟩ (abs_of_pos hr), zero_sub, Side.boundarySign, neg_smul, one_smul]
  | both =>
    have hnr := hn.trans hr
    rw [main hnr (fun _ ht => ⟨hnw.trans_le ht.1, ht.2.trans_lt hrw⟩)
      (fun z hk => Ioo_subset_Icc_self (abs_lt.mp (hbnd z hk))),
      hz (-r) ⟨hnw, hnr.trans hrw⟩ han, hz r ⟨hnw.trans hnr, hrw⟩ (abs_of_pos hr),
      sub_zero, Side.boundarySign, zero_smul]

end Yamabe.Manifolds.Stokes

end

end OAI
