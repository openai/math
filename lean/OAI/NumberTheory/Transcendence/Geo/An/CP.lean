module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Vector
public import OAI.NumberTheory.Transcendence.Geo.An.Separated
public import OAI.NumberTheory.Transcendence.Geo.An.Polynomial

/-!
# Complex projective space

As the complex points `CP ι = (PSpace ι).pt ℂ` of absolute projective space,
with homogeneous coordinates as in `PSpace.Rep` and affine coordinates
as in `PSpace.normVec`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Function CategoryTheory AlgebraicGeometry AlgebraicGeometry.PSpace

namespace OAI.NumberTheory.Transcendence.Analytic

abbrev CP (ι : Type) := (PSpace ι).pt ℂ

variable {ι : Type} {x y : CP ι} {i j : ι} {k : Reg}
  {T : Type*} [TopologicalSpace T] [Plots T] {t : T}

namespace CP

instance : T2Space (CP ι) := by
  have : Scheme.IsSeparated (PSpace ι) := by rw [PSpace.eq_proj]; infer_instance
  exact Scheme.pt.t2Space

theorem isOpen_inChart (i : ι) : IsOpen {x : CP ι | InChart x i} := by
  simp only [inChart_iff]
  exact (PSpace.chart i).isOpen.preimage Scheme.pt.continuous_support

theorem eventually_inChart (h : InChart x i) : ∀ᶠ y in 𝓝 x, InChart y i :=
  (isOpen_inChart i).eventually_mem h

@[fun_prop]
theorem regAt_normVec (h : InChart x i) : RegAt k (normVec i) x := by
  rw [regAt_pi']
  filter_upwards [eventually_inChart h] with y hy j
  exact (Scheme.pt.regAt_eval ((PSpace ι).regOn_rawOf _ _ _ (inChart_iff.mp hy))).congr
    ((eventually_inChart hy).mono fun _ hz => (hz.normVec_eq_eval j).symm)

@[fun_prop]
theorem regAt_ofChart (i : ι) (v : {j // j ≠ i} → ℂ) :
    RegAt k (ofChart i) v := by
  let z := ofChart i (MvPolynomial.X (R := ℂ))
  refine ((z.hom.regAt_pt _).comp regAt_id.pt_mvEval).congr ?_
  exact Eventually.of_forall fun w => by simp [Scheme.pt.pt_hom, z]

/-- Affine chart, omitting the unit coordinate. -/
def chart (i : ι) : Chart (CP ι) ({j // j ≠ i} → ℂ) := by
  refine RegChart.ofPartialEquiv {
    toFun := fun x j => normVec i x j
    invFun := ofChart i
    source := {x | InChart x i}
    target := Set.univ
    map_source' := mapsTo_univ _ _
    map_target' := fun _ _ => inChart_ofChart ..
    left_inv' := fun _ h => InChart.ofChart_normVec h
    right_inv' := fun _ _ => funext (normVec_ofChart_coe _)
  } (isOpen_inChart i) isOpen_univ ?_ (fun _ _ => regAt_ofChart ..)
  intro x h
  rw [regAt_pi']
  exact (eventually_inChart h).mono fun _ hy j => (regAt_normVec hy).apply j

@[simp] theorem chart_source (i : ι) : (chart i).source = {x | InChart x i} := rfl
theorem mem_chart_source : x ∈ (chart i).source ↔ InChart x i := Iff.rfl
@[simp] theorem chart_target (i : ι) : (chart i).target = Set.univ := rfl
theorem chart_apply (i : ι) (x : CP ι) : chart i x = (fun j : {j // j ≠ i} => normVec i x j) := rfl
theorem coe_chart_symm (i : ι) : ⇑(chart i).symm = ofChart i := rfl

theorem pureDim (ι : Type) [Finite ι] : PureDim (CP ι) (Nat.card ι - 1) := by
  classical
  cases nonempty_fintype ι
  intro x
  obtain ⟨i,h⟩ := exists_inChart x
  apply ((chart i).hasDim_iff h).mp
  simpa [Module.finrank_pi, Nat.card_eq_fintype_card] using pureDim_model _ (chart i x)

theorem cdim_eq [Finite ι] (x : CP ι) : cdim x = Nat.card ι - 1 :=
  (pureDim ι x).cdim_eq

instance [Finite ι] : CManifold (CP ι) := (pureDim ι).cManifold

variable {p : T → CP ι} {v : T → ι → ℂ}

theorem regAt_of_rep (hv : RegAt k v t)
    (hrep : ∀ᶠ u in 𝓝 t, Rep (p u) (v u)) : RegAt k p t := by
  obtain ⟨i,hi⟩ := hrep.self_of_nhds.unimod.exists_isUnit
  have h : ∀ᶠ u in 𝓝 t, v u i ≠ 0 := (hv.apply i).continuousAt.eventually_ne hi.ne_zero
  have h' : ∀ᶠ u in 𝓝 t, InChart (p u) i := by
    filter_upwards [hrep, h] with u hr hu
    exact hr.inChart_iff.mpr (isUnit_iff_ne_zero.mpr hu)
  rw [← (chart i).regAt_postcomp_iff (Reg.le_hol k) h', regAt_pi']
  filter_upwards [hv.eventually, h, eventually_eventually_nhds.mpr (hrep.and (h.and h'))]
    with u hvu hu he j
  refine ((hvu.apply j).div (hvu.apply i) hu).congr ?_
  filter_upwards [he] with w hw
  exact (div_eq_iff_mul_eq hw.2.1).mpr (by rw [mul_comm]; exact hw.1.mul_normVec hw.2.2 j)

theorem regAt_iff_exists_rep :
    RegAt k p t ↔ ∃ v, RegAt k v t ∧ ∀ᶠ u in 𝓝 t, Rep (p u) (v u) := by
  constructor
  · intro hp
    obtain ⟨i,h⟩ := exists_inChart (p t)
    exact ⟨_, (regAt_normVec h).comp hp,
      (hp.continuousAt.tendsto.eventually (eventually_inChart h)).mono fun _ hu => hu.rep⟩
  · rintro ⟨v,hv,hr⟩; exact regAt_of_rep hv hr

variable {w : ι → ℂ}

theorem unimod_iff_ne_zero : Unimod w ↔ w ≠ 0 := by
  simp [unimod_iff, isUnit_iff_ne_zero, funext_iff]

theorem rep_ne_zero (h : Rep x w) : w ≠ 0 :=
  unimod_iff_ne_zero.mp h.unimod

theorem rep_smul (h : Rep x w) {a : ℂ} (ha : a ≠ 0) : Rep x (a • w) :=
  h.unit_smul (Units.mk0 a ha)

theorem exists_regAt_rep (hp : RegAt k p t) (hw : Rep (p t) w) :
    ∃ v, RegAt k v t ∧ v t = w ∧ ∀ᶠ u in 𝓝 t, Rep (p u) (v u) := by
  obtain ⟨v,hv,hr⟩ := regAt_iff_exists_rep.mp hp
  obtain ⟨a,rfl⟩ := hr.self_of_nhds.exists_unit_smul hw
  refine ⟨fun u => a • v u, regAt_pi'.mpr ?_, rfl, hr.mono fun _ h => h.unit_smul a⟩
  exact hv.eventually.mono fun _ h i => regAt_const.mul (h.apply i)

theorem regAt_ofVec (hv : RegAt k v t) (hne : ∀ u, Unimod (v u)) :
    RegAt k (fun u => ofVec (v u) (hne u)) t :=
  regAt_of_rep hv (.of_forall fun _ => rep_ofVec ..)

instance [Nonempty ι] : Nonempty (CP ι) := ⟨ofChart (Classical.arbitrary _) 0⟩

theorem nonempty_iff : Nonempty (CP ι) ↔ Nonempty ι :=
  ⟨by rintro ⟨x⟩; obtain ⟨i,_⟩ := exists_inChart x; exact ⟨i⟩, fun _ => inferInstance⟩

section
variable [Nonempty ι]

open Classical in
/-- Projection, totalized arbitrarily at 0. -/
def proj (w : ι → ℂ) : CP ι :=
  if h : Unimod w then ofVec w h else Classical.arbitrary _

theorem rep_proj (h : w ≠ 0) : Rep (proj w) w := by
  rw [proj, dite_eq_left (unimod_iff_ne_zero.mpr h)]
  exact rep_ofVec ..

theorem proj_of_rep (h : Rep x w) : proj w = x :=
  (rep_proj (rep_ne_zero h)).unique h

theorem rep_iff_proj : Rep x w ↔ w ≠ 0 ∧ proj w = x :=
  ⟨fun h => ⟨rep_ne_zero h, proj_of_rep h⟩, by rintro ⟨h,rfl⟩; exact rep_proj h⟩

@[fun_prop] theorem regAt_proj (h : w ≠ 0) : RegAt k proj w :=
  regAt_of_rep regAt_id ((eventually_ne_nhds h).mono fun _ => rep_proj)
end

theorem exists_rep_norm [Fintype ι] (x : CP ι) {r : ℝ} (hr : 0 < r) :
    ∃ w, Rep x w ∧ ‖w‖ = r := by
  obtain ⟨w,h⟩ := exists_rep x
  have hp := norm_pos_iff.mpr (rep_ne_zero h)
  exact ⟨_, rep_smul h (a := (r / ‖w‖ : ℝ)) (Complex.ofReal_ne_zero.mpr (div_pos hr hp).ne'), by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hr hp),
      div_mul_cancel₀ _ hp.ne']⟩

instance [Finite ι] : CompactSpace (CP ι) := by
  cases nonempty_fintype ι
  have hn (v : Metric.sphere (0 : ι → ℂ) 1) : Unimod v.1 := by
    rw [unimod_iff_ne_zero]
    have := v.property
    intro h
    simp [h] at this
  refine Surjective.compactSpace
    (f := fun v => ofVec _ (hn v)) (continuous_iff_continuousAt.mpr fun v =>
      (regAt_ofVec (k := .hol) regAt_subtype_val hn).continuousAt) fun x => ?_
  obtain ⟨w,hw,e⟩ := exists_rep_norm x zero_lt_one
  exact ⟨⟨w, by simpa using e⟩, hw.ofVec_eq⟩

theorem dense_inChart (i : ι) : Dense {x : CP ι | InChart x i} := by
  have : Nonempty ι := ⟨i⟩
  have h : Dense {w : ι → ℂ | w i ≠ 0} :=
    (dense_compl_singleton (0 : ℂ)).preimage (isOpenMap_eval i)
  intro x
  obtain ⟨w,hw⟩ := exists_rep x
  rw [← proj_of_rep hw]
  refine closure_mono ?_ ((regAt_proj (k := .hol) (rep_ne_zero hw)).continuousAt
    |>.continuousWithinAt |>.mem_closure_image (h w))
  rintro _ ⟨u, (hu : u i ≠ 0), rfl⟩
  exact (rep_proj (show u ≠ 0 from by rintro rfl; exact hu rfl)).inChart_iff.mpr
    (isUnit_iff_ne_zero.mpr hu)

theorem range_ofChart (i : ι) :
    range (ofChart i) = {x : CP ι | InChart x i} :=
  Subset.antisymm (by rintro _ ⟨v,rfl⟩; exact inChart_ofChart ..)
    (fun _ h => ⟨_, InChart.ofChart_normVec h⟩)

theorem denseRange_ofChart (i : ι) : DenseRange (ofChart i : _ → CP ι) := by
  rw [DenseRange, range_ofChart]
  exact dense_inChart i

instance : PreconnectedSpace (CP ι) := by
  rcases isEmpty_or_nonempty (CP ι) with _|h
  · infer_instance
  obtain ⟨i⟩ := nonempty_iff.mp h
  constructor
  rw [← (denseRange_ofChart i).closure_range]
  exact (isPreconnected_range (continuous_iff_continuousAt.mpr fun v =>
    (regAt_ofChart (k := .hol) i v).continuousAt)).closure

end CP

end OAI.NumberTheory.Transcendence.Analytic
