module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Grid

/-! Orbit measures. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand

open Langlands

open Langlands.ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Langlands.Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}


open Tower.Level

variable {x y : L.Pt}

lemma Away.orbitLaw_eq (h : Away x) :
    orbitLaw x = (TimeGroup.kappa L.K).map (fun z : L.Z => z • x) := dite_eq_right h

lemma compact_orbitLaw (x : L.CompactPt) :
    orbitLaw x.pt = (L.compactLaw x.label).map (·.pt) := dite_eq_left x.compact

lemma roam (x : L.Pt) : Measurable (fun z : L.Z => z • x) :=
  (continuous_id.smul continuous_const).measurable

abbrev Car (L : T.Level) := ↥(range (track (L := L)))

abbrev car (x : L.Pt) : Car L := ⟨track x, x, rfl⟩

abbrev start (i : Car L) : L.Pt := i.prop.choose

lemma track_start (i : Car L) : track (start i) = i := i.prop.choose_spec

lemma eta_apply {s : Set L.Pt} (hs : MeasurableSet s) :
    eta L s = ∑' i : Car L, orbitLaw (start i) s := Measure.sum_apply _ hs

variable [Grid L]

lemma orbitLaw_eq (e : track y = track x) : orbitLaw y = orbitLaw x := by
  obtain ⟨z,rfl⟩ : y ∈ track x := by rw [← e]; exact MulAction.mem_orbit_self _
  by_cases h : Away x
  · have m := measurePreserving_mul_right (TimeGroup.kappa L.K) z
    have a : (fun w : L.Z => w • z • x) = (fun w : L.Z => w • x) ∘ (· * z) :=
      funext fun w => (mul_smul ..).symm
    rw [(h.smul z).orbitLaw_eq, h.orbitLaw_eq, a, ← Measure.map_map (roam x) m.measurable, m.map_eq]
  · let p : L.CompactPt := ⟨x,not_not.mp h⟩
    change orbitLaw (z • p).pt = orbitLaw p.pt
    rw [compact_orbitLaw, compact_orbitLaw, CompactPt.label_smul]

lemma orbitLaw_inv (x : L.Pt) (z : L.Z) :
    (orbitLaw x).map (z • ·) = orbitLaw x := by
  have bz := (show Continuous (z • · : L.Pt → L.Pt) by fun_prop).measurable
  by_cases h : Away x
  · have m := measurePreserving_mul_left (TimeGroup.kappa L.K) z
    have a : (z • ·) ∘ (fun w : L.Z => w • x) = (fun w : L.Z => w • x) ∘ (z * ·) :=
      funext fun w => (mul_smul ..).symm
    rw [h.orbitLaw_eq, Measure.map_map bz (roam x), a,
      ← Measure.map_map (roam x) m.measurable, m.map_eq]
  · let p : L.CompactPt := ⟨x,not_not.mp h⟩
    change (orbitLaw p.pt).map _ = orbitLaw p.pt
    have c := (CompactPt.isOpenEmbedding_pt (L := L)).continuous.measurable
    rw [compact_orbitLaw, Measure.map_map bz c]
    change (L.compactLaw _).map (CompactPt.pt ∘ (z • ·)) = _
    rw [← Measure.map_map c (show Continuous (z • · : L.CompactPt → L.CompactPt) by fun_prop).measurable,
      L.map_compactLaw_smul]

lemma orbitLaw_ae (x : L.Pt) : ∀ᵐ y ∂orbitLaw x, y ∈ track x := by
  have m := (open_track x).measurableSet
  by_cases h : Away x
  · rw [h.orbitLaw_eq, ae_map_iff (p := fun y => y ∈ track x) (roam x).aemeasurable m]
    exact Filter.Eventually.of_forall fun z => ⟨z,rfl⟩
  · let p : L.CompactPt := ⟨x,not_not.mp h⟩
    change ∀ᵐ y ∂orbitLaw p.pt, _
    rw [compact_orbitLaw, ae_map_iff (p := fun y => y ∈ track x) CompactPt.isOpenEmbedding_pt.continuous.measurable.aemeasurable m]
    filter_upwards [L.ae_compactLaw p.label] with y hy
    obtain ⟨z,rfl⟩ := (p.label_eq y).mp hy.symm
    exact ⟨z,rfl⟩

lemma eta_on_track (x : L.Pt) : (eta L).restrict (track x) = orbitLaw x := by
  ext s hs
  rw [Measure.restrict_apply hs, eta_apply (hs.inter (open_track x).measurableSet),
    tsum_eq_single (car x)]
  · rw [orbitLaw_eq (show track (start (car x)) = track x from track_start _),
      ← Measure.restrict_apply hs, Measure.restrict_eq_self_of_ae_mem (orbitLaw_ae x)]
  · intro i hi
    have a := orbitLaw_ae (start i)
    refine measure_mono_null (t := (track (start i))ᶜ) ?_ a
    exact fun y hy q => hi (Subtype.ext ((track_start i).symm.trans (track_eq ⟨y,q,hy.2⟩)))

lemma eta_sub_track {V : Set L.Pt} (h : V ⊆ track x) : eta L V = orbitLaw x V := by
  rw [← eta_on_track, Measure.restrict_eq_self _ h]

lemma eta_inv (z : L.Z) : MeasurePreserving (z • ·) (eta L) (eta L) := by
  have m : Measurable (z • · : L.Pt → L.Pt) := (show Continuous (z • · : L.Pt → L.Pt) by fun_prop).measurable
  refine ⟨m, ?_⟩
  ext s hs
  rw [Measure.map_apply m hs, eta_apply (m hs), eta_apply hs]
  refine tsum_congr fun _ => ?_
  rw [← Measure.map_apply m hs, orbitLaw_inv]

lemma eta_compact (x : L.CompactPt) : eta L (track x.pt) = 1 := by
  rw [← Measure.restrict_apply_univ, eta_on_track, compact_orbitLaw, Measure.map_apply
    CompactPt.isOpenEmbedding_pt.continuous.measurable MeasurableSet.univ, preimage_univ,
    measure_univ]

omit [Grid L] [B.R.NeutralTensor] in
lemma kappa_time (L : T.Level) :
    MeasurePreserving (fun z : L.Z => z.1.toAdd) (TimeGroup.kappa L.K) volume :=
  TimeGroup.preserving_toAdd.comp measurePreserving_fst

lemma eta_strip (h : Away x) (a b : ℝ) :
    eta L (strip x a b) = ENNReal.ofReal (b-a) := by
  have v : IsOpen (strip x a b) := Grid.isOpen _ _ (isOpen_Ioo.preimage continuous_fst.toAdd)
  have e : (fun z : L.Z => z • x) ⁻¹' strip x a b = (fun z : L.Z => z.1.toAdd) ⁻¹' Ioo a b :=
    Set.ext fun z => h.mem z
  rw [eta_sub_track strip_track, h.orbitLaw_eq, Measure.map_apply (roam x) v.measurableSet,
    e, (kappa_time L).measure_preimage measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo]

theorem onOrbit : OnOrbit L := ⟨eta_on_track, eta_inv, eta_compact, eta_strip⟩

lemma orbitLaw_pos (x : L.Pt) {s : Set L.Pt} (hs : IsOpen s) (hx : x ∈ s) :
    0 < orbitLaw x s := by
  by_cases h : Away x
  · rw [h.orbitLaw_eq, Measure.map_apply (roam x) hs.measurableSet]
    exact (hs.preimage (show Continuous (fun z : L.Z => z • x) by fun_prop)).measure_pos _
      ⟨1, by simpa using hx⟩
  · let p : L.CompactPt := ⟨x,not_not.mp h⟩
    change 0 < orbitLaw p.pt s
    have c := (CompactPt.isOpenEmbedding_pt (L := L)).continuous
    rw [compact_orbitLaw, Measure.map_apply c.measurable hs.measurableSet]
    have k : p ∈ (L.compactLaw p.label).support := by rw [L.support_compactLaw]; exact rfl
    exact ((L.compactLaw p.label).mem_support_iff_forall p).mp k _
      ((hs.preimage c).mem_nhds hx)

instance : (eta L).IsOpenPosMeasure := by
  constructor
  rintro s hs ⟨x,hx⟩
  exact ((orbitLaw_pos x hs hx).trans_le
    (by rw [← eta_on_track]; exact Measure.restrict_le_self _)).ne'

lemma Cell.pos {V : Set L.Pt} (c : Cell V) : 0 < eta L V :=
  c.isOpen.measure_pos _ c.nonempty

lemma Cell.finite {V : Set L.Pt} (c : Cell V) : eta L V < ∞ := by
  cases c with
  | compact x =>
    change eta L (track _) < _
    rw [eta_compact]
    exact ENNReal.one_lt_top
  | strip h _ => rw [eta_strip h]; exact ENNReal.ofReal_lt_top

lemma Cell.real_pos {V : Set L.Pt} (c : Cell V) : 0 < (eta L).real V :=
  ENNReal.toReal_pos c.pos.ne' c.finite.ne

instance : IsLocallyFiniteMeasure (eta L) where
  finiteAtNhds x := by
    obtain ⟨_,c,h⟩ := cell_cover x
    exact ⟨_,c.isOpen.mem_nhds h, c.finite⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
