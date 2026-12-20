module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Fog

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {L P : Type} [One L] [TopologicalSpace L] [MeasurableSpace L]
  [TopologicalSpace P]

/-- Near `r 1`, functional `I` is pushforward along `r` of a continuous density
localized near 1 and taking value `d` there. -/
def Radial (ν : Measure L) (r : L → P) (I : (P → ℂ) → ℂ) (d : ℂ) : Prop :=
  ∃ D : C_c(L, ℂ), D 1 = d ∧ (∀ z ∈ tsupport D, r z = r 1 → z = 1) ∧
    ∃ U ∈ 𝓝 (r 1), ∀ p, Continuous p → Function.support p ⊆ U →
      I p = ∫ z, D z * p (r z) ∂ν

namespace Radial

variable {ν : Measure L} {r : L → P} {I J : (P → ℂ) → ℂ} {d d' : ℂ}

theorem zero : Radial ν r (fun _ => 0) 0 := by
  refine ⟨0,rfl,?_,univ,univ_mem,?_⟩ <;> simp

theorem congr_near (h : Radial ν r I d) {U} (hu : U ∈ 𝓝 (r 1))
    (he : ∀ p, Continuous p → Function.support p ⊆ U → I p = J p) : Radial ν r J d := by
  obtain ⟨D,e,m,V,hv,l⟩ := h
  exact ⟨D,e,m,U ∩ V, inter_mem hu hv, fun p pc ps =>
    (he p pc (ps.trans inter_subset_left)).symm.trans (l p pc (ps.trans inter_subset_right))⟩

theorem congr (h : Radial ν r I d) (he : ∀ p, Continuous p → I p = J p) :
    Radial ν r J d := h.congr_near univ_mem fun p pc _ => he p pc

theorem scale (h : Radial ν r I d) (c : ℂ) : Radial ν r (fun p => c * I p) (c*d) := by
  obtain ⟨D,rfl,m,U,hu,l⟩ := h
  refine ⟨c • D,rfl, fun z hz => m z (tsupport_smul_subset_right (fun _ => c) D hz),
    U,hu, fun p pc ps => ?_⟩
  simp [l p pc ps, mul_assoc,integral_const_mul]

variable [OpensMeasurableSpace L] [IsFiniteMeasureOnCompacts ν]

theorem add (h : Radial ν r I d) (h' : Radial ν r J d') (cr : Continuous r) :
    Radial ν r (fun p => I p + J p) (d+d') := by
  obtain ⟨C,rfl,m,U,hu,l⟩ := h
  obtain ⟨D,rfl,m',V,hv,l'⟩ := h'
  refine ⟨C+D,rfl, ?_,U∩V,inter_mem hu hv,fun p pc ps => ?_⟩
  · intro z hz
    rcases tsupport_add C D hz with hz|hz
    · exact m z hz
    · exact m' z hz
  have cc : Continuous (fun z => p (r z)) := pc.comp cr
  simp [l p pc (ps.trans inter_subset_left), l' p pc (ps.trans inter_subset_right), add_mul,
    integral_add (μ := ν) (Fog.mul_integrable C cc) (Fog.mul_integrable D cc)]

variable [T2Space P] [LocallyCompactSpace P] [ν.IsOpenPosMeasure]

theorem eq_zero (h : Radial ν r (fun _ => 0) d) (cr : Continuous r) : d = 0 := by
  by_contra hd
  obtain ⟨D,e,m,U,hu,l⟩ := h.scale d⁻¹
  rw [inv_mul_cancel₀ hd] at e
  let K := tsupport D ∩ {z | (D z).re ≤ 0}
  have ko : IsOpen (r '' K)ᶜ :=
    ((D.hasCompactSupport.isCompact.inter_right (isClosed_le (by fun_prop) continuous_const)).image cr).isClosed.isOpen_compl
  have one : r 1 ∈ interior U ∩ (r '' K)ᶜ := by
    refine ⟨mem_interior_iff_mem_nhds.mpr hu, ?_⟩
    rintro ⟨z,⟨hz,hn⟩,hz'⟩
    norm_num [m z hz hz',e] at hn
  obtain ⟨w,e',_,s,n⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton
    (isOpen_interior.inter ko) (singleton_subset_iff.mpr one)
  have e' : w (r 1) = 1 := e' rfl
  have p : Continuous (fun y => (w y : ℂ)) := by fun_prop
  have l' := l _ p fun y hy => interior_subset
    (s (subset_tsupport _ (show w y ≠ 0 by simpa using hy))).1
  let f := fun z => D z * (w (r z) : ℂ)
  have fs : HasCompactSupport f := D.hasCompactSupport.mul_right
  have ne : 0 < ∫ z, RCLike.re (f z) ∂ν := by
    change 0 < ∫ z, (f z).re ∂ν
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
      (by unfold f; fun_prop) (fs.comp_left Complex.zero_re) ?_ (by simp [f,e,e'])
    intro z
    by_cases hz : w (r z) = 0
    · simp [f,hz]
    by_cases hn : D z = 0
    · simp [f,hn]
    have re : 0 < (D z).re := not_le.mp fun hle =>
      (s (subset_tsupport _ hz)).2 ⟨z,⟨subset_tsupport _ hn,hle⟩,rfl⟩
    simpa [f] using mul_nonneg re.le (n (r z)).1
  have iz : ∫ z, f z ∂ν = 0 := l'.symm.trans (mul_zero _)
  rw [integral_re (show Integrable f ν from Fog.mul_integrable D (p.comp cr)), iz, map_zero] at ne
  exact lt_irrefl _ ne

theorem unique (h : Radial ν r I d) (h' : Radial ν r I d') (cr : Continuous r) : d = d' := by
  have j := h.add (h'.scale (-1)) cr
  simp only [neg_one_mul, add_neg_cancel] at j
  exact sub_eq_zero.mp (j.eq_zero cr)

end Radial

end OAI.NumberTheory.RankCircuits.LT.Geo
