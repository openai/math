module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Crop
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CropThrough

/-!
# Splitting tails through crop and growth
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

section
variable [Digit] {A : Arena} {t : Therm} {ι : Type} [Finite ι]

namespace Parts

variable {B L H : DigitBand ι} {p : B.Parts L H} {s : Tail} {δ ε : ℝ}

section
variable {x : A (Labels B)}

lemma SplitsLow.toSplits (h : p.SplitsLow t x δ) : p.Splits t .low x δ := h

lemma SplitsHigh.toSplits (h : p.SplitsHigh t x δ) : p.Splits t .high x δ := h

lemma Splits.enlarge (h : p.Splits t s x δ) (le : δ ≤ ε) : p.Splits t s x ε := by
  cases s <;> obtain ⟨y, hy⟩ := h <;> exact ⟨y, hy.trans le⟩

lemma Splits.transfer (h : p.Splits t s x δ) {y : A (Labels B)} (hy : dist y x ≤ ε) :
    p.Splits t s y (ε + δ) := by
  cases s <;> obtain ⟨z, hz⟩ := h <;>
    exact ⟨z, (dist_triangle ..).trans (add_le_add hy hz)⟩

lemma Splits.error (h : p.Splits t s x 0) {y : A (Labels B)} (hy : dist y x ≤ ε) :
    p.Splits t s y ε :=
  (h.transfer hy).enlarge (add_zero ε).le

lemma Splits.change (h : p.Splits t s x δ)
    {M N : DigitBand ι} (q : B.Parts M N) (a : M = L) (b : N = H) :
    q.Splits t s x δ := by
  subst M N; exact h

end

lemma cold (p : B.Parts L H) :
    p.Splits t .low (A.anchor _ t.l) 0 :=
  ⟨A.anchor _ t.l, by rw [p.splice_anchor, dist_self]⟩

lemma hot (p : B.Parts L H) :
    p.Splits t .high (A.anchor _ t.u) 0 :=
  ⟨A.anchor _ t.u, by rw [p.splice_anchor, dist_self]⟩

lemma splice_splits (p : B.Parts L H) {c : ι → ℤ}
    {x : A (Labels L)} (hx : (L.cut c).Splits t s x δ)
    {y : A (Labels H)} (hy : (H.cut c).Splits t s y ε) :
    (B.cut c).Splits t s (p.splice x y) (δ + ε) := by
  cases s <;> obtain ⟨x', hx'⟩ := hx <;> obtain ⟨y', hy'⟩ := hy <;>
    have h := (p.dist_splice ..).trans (add_le_add hx' hy') <;>
    rw [p.splice_cut, splice_anchor] at h <;> exact ⟨_, h⟩

end Parts

variable {B : DigitBand ι} {c : ι → ℤ}

lemma splits_low_free (h : Vacant (B.low c)) (x : A (Labels B)) :
    (B.cut c).Splits t .low x 0 := by
  suffices ∀ {X} (p : B.Parts (B.low c) X), X = B → p.Splits t .low x 0 by
    exact this (B.cut c) (high_full h)
  rintro X p rfl
  exact ⟨x, by rw [p.splice_right, dist_self]⟩

lemma splits_high_free (h : Vacant (B.high c)) (x : A (Labels B)) :
    (B.cut c).Splits t .high x 0 := by
  suffices ∀ {X} (p : B.Parts X (B.high c)), X = B → p.Splits t .high x 0 by
    exact this (B.cut c) (low_full h)
  rintro X p rfl
  exact ⟨x, by rw [p.splice_left, dist_self]⟩

lemma grow_splits_low {C : DigitBand ι} (h : C ≤ B) {x : A (Labels C)} {δ : ℝ}
    (hc : c ≤ C.hi) (hx : (C.cut c).Splits t .low x δ) :
    (B.cut c).Splits t .low (grow t h x) δ := by
  unfold grow
  simpa only [zero_add, add_zero] using (B.cut C.lo).splice_splits (Parts.cold _)
    ((finish h).splice_splits hx (splits_low_free (vacant_cuts hc B).1 _))

lemma grow_splits_high {C : DigitBand ι} (h : C ≤ B) {x : A (Labels C)} {δ : ℝ}
    (hc : C.lo ≤ c) (hx : (C.cut c).Splits t .high x δ) :
    (B.cut c).Splits t .high (grow t h x) δ := by
  unfold grow
  simpa only [zero_add, add_zero] using (B.cut C.lo).splice_splits
    (splits_high_free (vacant_cuts hc B).2 _) ((finish h).splice_splits hx (Parts.hot _))

namespace BandLemmas

lemma splitsLow_grow {B C : DigitBand ι} (k : C ≤ B) (x : A (Labels C)) {c : ι → ℤ}
      (hc : c ≤ C.lo) :
    (B.cut c).SplitsLow t (grow t k x) 0 := by
  exact grow_splits_low k (hc.trans fun i => (C i).le) (splits_low_free (vacant_low hc) _)

lemma splitsHigh_grow {B C : DigitBand ι} (k : C ≤ B) (x : A (Labels C)) {c : ι → ℤ}
      (hc : C.hi ≤ c) :
    (B.cut c).SplitsHigh t (grow t k x) 0 := by
  exact grow_splits_high k (le_trans (fun i => (C i).le) hc) (splits_high_free (vacant_high hc) _)

lemma splitsLow_weaken {B : DigitBand ι} {x : A (Labels B)} {c d : ι → ℤ} {δ : ℝ}
      (h : (B.cut c).SplitsLow t x δ) (le : d ≤ c) :
    (B.cut d).SplitsLow t x δ := by
  obtain ⟨y, hy⟩ := h
  refine Parts.Splits.error (s := .low) ?_ hy
  simpa using (B.cut c).splice_splits (Parts.cold _)
    (splits_low_free (vacant_cuts le B).1 y)

lemma splitsHigh_weaken {B : DigitBand ι} {x : A (Labels B)} {c d : ι → ℤ} {δ : ℝ}
      (h : (B.cut c).SplitsHigh t x δ) (le : c ≤ d) :
    (B.cut d).SplitsHigh t x δ := by
  obtain ⟨y, hy⟩ := h
  refine Parts.Splits.error (s := .high) ?_ hy
  simpa using (B.cut c).splice_splits (splits_high_free (vacant_cuts le B).2 y)
    (Parts.hot _)

variable [Arena.Facts]

lemma splitLow_grade {B L H : DigitBand ι} {p : B.Parts L H} {x : A (Labels B)} {δ : ℝ}
      (h : p.SplitsLow t x δ) :
    dist x (p.splice (A.anchor _ t.l) (Arena.gradeK p.split x)) ≤ 2 * δ := by
  obtain ⟨y, hy⟩ := h
  rw [two_mul]
  refine (dist_triangle ..).trans (add_le_add hy ?_)
  have h := (Arena.dist_gradeK p.split _ _).trans hy
  rw [p.k_splice] at h
  simpa [Parts.splice] using (dist_comm ..).le.trans h

lemma splitHigh_grade {B L H : DigitBand ι} {p : B.Parts L H} {x : A (Labels B)} {δ : ℝ}
      (h : p.SplitsHigh t x δ) :
    dist x (p.splice (Arena.gradeQ p.split x) (A.anchor _ t.u)) ≤ 2 * δ := by
  obtain ⟨y, hy⟩ := h
  rw [two_mul]
  refine (dist_triangle ..).trans (add_le_add hy ?_)
  have h := (Arena.dist_gradeQ p.split _ _).trans hy
  rw [p.q_splice] at h
  simpa [Parts.splice] using (dist_comm ..).le.trans h

lemma splits_gradeQ {B L H : DigitBand ι} (p : B.Parts L H) {c : ι → ℤ} {s : Tail}
      {x : A (Labels B)} {δ : ℝ} (h : (B.cut c).Splits t s x δ) :
    (L.cut c).Splits t s (Arena.gradeQ p.split x) δ := by
  cases s <;> obtain ⟨y, hy⟩ := h <;> have h := (Arena.dist_gradeQ p.split _ _).trans hy <;>
    rw [gradeQ_splice, Arena.gradeQ_anchor] at h <;> exact ⟨_, h⟩

lemma splits_gradeK {B L H : DigitBand ι} (p : B.Parts L H) {c : ι → ℤ} {s : Tail}
      {x : A (Labels B)} {δ : ℝ} (h : (B.cut c).Splits t s x δ) :
    (H.cut c).Splits t s (Arena.gradeK p.split x) δ := by
  cases s <;> obtain ⟨y, hy⟩ := h <;> have h := (Arena.dist_gradeK p.split _ _).trans hy <;>
    rw [gradeK_splice, Arena.gradeK_anchor] at h <;> exact ⟨_, h⟩

lemma splits_crop {B C : DigitBand ι} (k : C ≤ B) {c : ι → ℤ} {s : Tail}
      {x : A (Labels B)} {δ : ℝ} (h : (B.cut c).Splits t s x δ) :
    (C.cut c).Splits t s (crop k x) δ := by
  exact splits_gradeQ (finish k) (splits_gradeK _ h)

lemma split_crop {B C : DigitBand ι} (k : C ≤ B) {j : ℤ} {s : Tail}
      {x : A (Labels B)} {δ : ℝ} (h : B.Split t s j x δ) :
    C.Split t s j (crop k x) δ := by
  exact splits_crop _ h

lemma dist_grow_crop {B C : DigitBand ι} (k : C ≤ B) {x : A (Labels B)} {δ ε : ℝ}
      (hl : (B.cut C.lo).SplitsLow t x δ)
      (hh : (B.cut C.hi).SplitsHigh t x ε) :
    dist x (grow t k (crop k x)) ≤ 2 * δ + 2 * ε := by
  have f := (splits_gradeK (B.cut C.lo) hh.toSplits).change (finish k)
    (finish_eq k).1 (finish_eq k).2
  refine (dist_triangle ..).trans (add_le_add (splitLow_grade hl) ?_)
  rw [grow, (Parts.isometry_left _ _).dist_eq]
  exact splitHigh_grade f

lemma grow_grow (t : Therm) {B C D : DigitBand ι} (h : D ≤ C) (k : C ≤ B) (x : A (Labels D)) :
    grow t k (grow t h x) = grow t (h.trans k) x := by
  have a : D.lo ≤ C.hi := fun i => (D i).le.trans (h i).2
  have b : C.lo ≤ D.hi := fun i => (h i).1.trans (D i).le
  have w := dist_grow_crop (h.trans k) (t := t)
    (grow_splits_low k a (splitsLow_grow h x le_rfl))
    (grow_splits_high k b (splitsHigh_grow h x le_rfl))
  have r : crop h (grow t h x) = x := by rw [crop, grow, Parts.k_splice, Parts.q_splice]
  rw [crop_grow _ h, r] at w
  simpa using w

end BandLemmas
end

theorem CropLaw.of_prerequisites [Arena.Facts] : CropLaw where
  isometry_grow := BandLemmas.isometry_grow
  grow_self := BandLemmas.grow_self
  grow_grow := BandLemmas.grow_grow
  wMap_grow := BandLemmas.wMap_grow
  grow_steps := BandLemmas.grow_steps
  crop_self := BandLemmas.crop_self
  dist_crop := BandLemmas.dist_crop
  crop_grow := BandLemmas.crop_grow
  crop_steps := BandLemmas.crop_steps
  crop_step := BandLemmas.crop_step
  length_steps := BandLemmas.length_steps
  length_step := BandLemmas.length_step
  caps_crop := BandLemmas.caps_crop
  crop_stitch := BandLemmas.crop_stitch
  gradeQ_splice := BandLemmas.gradeQ_splice
  gradeQ_cut := BandLemmas.gradeQ_cut
  gradeK_splice := BandLemmas.gradeK_splice
  gradeK_cut := BandLemmas.gradeK_cut

end OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand
