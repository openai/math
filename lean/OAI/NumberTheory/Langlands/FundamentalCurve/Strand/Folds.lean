module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.OrbitLaw
public import OAI.NumberTheory.Langlands.OrbitsRestrict

/-! Comparing two levels geometrically. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand

open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}


open Tower.Level

section Abstract

variable {B' : Base} [B'.R.NeutralTensor] {T' : Tower B'} {M : T'.Level}
    {f : M.Pt → L.Pt} {q : M.Z → L.Z}

structure Folds (f : M.Pt → L.Pt) (q : M.Z → L.Z) : Prop where
  cont : Continuous f
  surj : Function.Surjective f
  track_pre (y) : f ⁻¹' track (f y) = track y
  acts (z y) : f (z • y) = q z • f y
  away (y) : Away (f y) ↔ Away y
  time (z) : (q z).1 = z.1
  haar : MeasurePreserving q (TimeGroup.kappa M.K) (TimeGroup.kappa L.K)
  compact {y} : ¬ Away y → (orbitLaw y).map f = orbitLaw (f y)

namespace Folds

variable (p : Folds f q)
include p

lemma law (y) : (orbitLaw y).map f = orbitLaw (f y) := by
  by_cases h : Away y
  · have e : f ∘ (fun z : M.Z => z • y) = (fun u : L.Z => u • f y) ∘ q :=
      funext fun z => p.acts z y
    rw [h.orbitLaw_eq, ((p.away y).mpr h).orbitLaw_eq, Measure.map_map p.cont.measurable (roam y),
      e, ← Measure.map_map (roam _) p.haar.measurable, p.haar.map_eq]
  exact p.compact h

lemma track_image (y) : f '' track y = track (f y) := by
  rw [← p.track_pre, image_preimage_eq _ p.surj]

lemma preserving [Grid L] : MeasurePreserving f (eta M) (eta L) := by
  refine ⟨p.cont.measurable, ?_⟩
  let F (i : Car M) := car (f (start i))
  have im (i : Car M) : f '' (i : Set M.Pt) = F i := by
    show f '' (i : Set M.Pt) = track (f (start i))
    rw [← p.track_image, track_start]
  have pre (i) : f ⁻¹' (F i : Set L.Pt) = (i : Set M.Pt) :=
    (p.track_pre _).trans (track_start _)
  have bij : Function.Bijective F := by
    constructor
    · intro i j e
      exact Subtype.ext (by rw [← pre i, ← pre j, e])
    · rintro ⟨_,x,rfl⟩
      obtain ⟨y,rfl⟩ := p.surj x
      exact ⟨car y, Subtype.ext ((im _).symm.trans (p.track_image y))⟩
  ext s hs
  rw [Measure.map_apply p.cont.measurable hs, eta_apply (p.cont.measurable hs), eta_apply hs]
  rw [← (Equiv.ofBijective F bij).tsum_eq (fun j : Car L => orbitLaw (start j) s)]
  refine tsum_congr fun i => ?_
  rw [← Measure.map_apply p.cont.measurable hs, p.law,
    orbitLaw_eq (show track (f (start i)) = track (start (F i)) from (track_start (F i)).symm)]
  rfl

variable [Grid L]

lemma strip_pre (y) (h : Away (f y)) (a b) : f ⁻¹' strip (f y) a b = strip y a b := by
  ext x
  constructor
  · intro hx
    obtain ⟨z,rfl⟩ : x ∈ track y := by
      rw [← p.track_pre]
      exact strip_track hx
    rw [mem_preimage, p.acts, h.mem, p.time] at hx
    exact ⟨z,hx,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    change f (z • y) ∈ strip (f y) a b
    rw [p.acts, h.mem, p.time]
    exact hz

lemma cell_pre {V} (c : Cell V) : Cell (f ⁻¹' V) := by
  cases c with
  | compact x =>
    obtain ⟨y,e⟩ := p.surj x.pt
    change Cell (f ⁻¹' track x.pt)
    have k : ¬ Away y := by rw [← p.away, e]; exact fun h => h x.compact
    rw [← e, p.track_pre]
    exact .compact ⟨y,not_not.mp k⟩
  | @strip x h _ _ b =>
    obtain ⟨y,rfl⟩ := p.surj x
    rw [p.strip_pre _ h]
    exact .strip ((p.away _).mp h) b

lemma cell_post {V} (c : Cell V) : Cell (f '' V) ∧ f ⁻¹' (f '' V) = V := by
  cases c with
  | compact y =>
    change Cell (f '' track y.pt) ∧ f ⁻¹' (f '' track y.pt) = track y.pt
    have k : ¬ Away (f y.pt) := fun h => (p.away _).mp h y.compact
    rw [p.track_image]
    exact ⟨.compact ⟨_,not_not.mp k⟩, p.track_pre _⟩
  | strip h b =>
    have g := (p.away _).mpr h
    rw [← p.strip_pre _ g, image_preimage_eq _ p.surj]
    exact ⟨.strip g b,rfl⟩

end Folds

end Abstract

variable [HaveSpectrum] [HaveCompact] [B.Valid] [T.Valid] {M : T.Level}

lemma folds_restrictPt (h : L ≤ M) :
    Folds (restrictPt h) (TimeGroup.map (projOfLE h)) where
  cont := continuous_restrictPt h
  surj := surjective_restrictPt h
  track_pre := (quotientPoints h).preimage_orbit
  acts := restrictPt_smul h
  away y := not_congr (isCompact_orbit_restrictPt_iff h y)
  time _ := rfl
  haar := TimeGroup.kappa_preserving _ (projOfLE_surjective h)
  compact {y} hy := by
    let u : M.CompactPt := ⟨y,not_not.mp hy⟩
    change (orbitLaw u.pt).map _ = orbitLaw (restrictCompactPt h u).pt
    rw [compact_orbitLaw, compact_orbitLaw, label_restrictCompactPt, ← map_restrictCompactPt h,
      Measure.map_map (continuous_restrictPt h).measurable
        CompactPt.isOpenEmbedding_pt.continuous.measurable,
      Measure.map_map CompactPt.isOpenEmbedding_pt.continuous.measurable
        (continuous_restrictCompactPt h).measurable]
    rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
