module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Crop
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CropCross

/-!
# Finite cropping through splices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace BandLemmas

variable [Digit] {A : Arena} {ι : Type} [Finite ι]

open StateCross

lemma isometry_grow (t : Therm) {B C : DigitBand ι} (h : C ≤ B) :
    Isometry (grow (A := A) t h) := by
  exact (Parts.isometry_left _ _).comp (Parts.isometry_right _ _)

lemma wMap_grow (t : Therm) {B C : DigitBand ι} (h : C ≤ B) :
    WMap (grow (A := A) t h) := by
  exact (wMap_left (Parts.wMap_splice _) _).comp (wMap_right (Parts.wMap_splice _) _)

lemma grow_self (t : Therm) {B : DigitBand ι} (x : A (Labels B)) :
    grow t le_rfl x = x := by
  suffices ∀ {M X Y : DigitBand ι} (p : B.Parts X M) (q : M.Parts B Y), M = B →
      p.splice (A.anchor _ t.l) (q.splice x (A.anchor _ t.u)) = x by
    exact this (B.cut _) (finish le_rfl) (high_full (vacant_low le_rfl))
  rintro _ _ _ p q rfl
  rw [p.splice_right, q.splice_left]

lemma grow_steps {B C : DigitBand ι} (h : C ≤ B) (t : Therm)
      (c : ι → ℤ) (cl : C.lo ≤ c) (cr : c ≤ C.hi) :
    grow t h (C.steps A t c) = B.steps A t c := by
  rw [← (B.cut C.lo).splice_steps, ← (finish h).splice_steps,
    steps_cold _ (vacant_cuts cl B).2, steps_hot _ (vacant_cuts cr B).1]
  rfl

lemma length_steps (B : DigitBand ι) (t : Therm) (c : ι → ℤ) :
    A.length (B.steps A t c) =
      t.l * width (Labels B) + t.width * width (Labels (B.high c)) := by
  rw [steps, Parts.length_splice, A.length_anchor, A.length_anchor,
    (B.cut c).width_eq, Therm.width]
  ring

lemma length_step (B : DigitBand ι) (t : Therm) (j : ℤ) :
    A.length (B.step A t j) =
      t.l * width (Labels B) + t.width * width (Labels (B.high (fun _ => j))) := by
  exact length_steps ..

variable [Arena.Facts]

lemma crop_self {B : DigitBand ι} (x : A (Labels B)) :
    crop le_rfl x = x := by
  conv_lhs => rw [← grow_self .unit x]
  rw [grow, crop, Parts.k_splice, Parts.q_splice]

lemma crop_steps {B C : DigitBand ι} (h : C ≤ B) (t : Therm) (c : ι → ℤ) :
    crop h (B.steps A t c) = C.steps A t c := by
  rw [← (B.cut C.lo).splice_steps, crop, Parts.k_splice,
    ← (finish h).splice_steps, Parts.q_splice]

lemma crop_step {B C : DigitBand ι} (h : C ≤ B) (t : Therm) (j : ℤ) :
    crop h (B.step A t j) = C.step A t j := by
  exact crop_steps ..

section
omit [Finite ι]

lemma dist_crop {B C : DigitBand ι} (h : C ≤ B) (x y : A (Labels B)) :
    dist (crop h x) (crop h y) ≤ dist x y := by
  exact (Arena.dist_gradeQ ..).trans (Arena.dist_gradeK ..)

lemma caps_crop {B C : DigitBand ι} (h : C ≤ B) {x : A (Labels B)}
      {l u : ℝ} (hx : Arena.Caps l u x) : Arena.Caps l u (crop h x) := by
  exact (hx.gradeK (Parts.good _)).gradeQ (Parts.good _)

lemma gradeQ_cut {B L H : DigitBand ι} (p : B.Parts L H) (c : ι → ℤ)
      (x : A (Labels L)) (y : A (Labels H)) :
    Arena.gradeQ (B.cut c).split (p.splice x y) =
      (p.low c).splice (Arena.gradeQ (L.cut c).split x) (Arena.gradeQ (H.cut c).split y) := by
  exact (crossed p (B.cut c) (L.cut c) (H.cut c) (p.low c) (p.high c)).gradeQ ..

lemma gradeQ_splice {B L H : DigitBand ι} (p : B.Parts L H) (c : ι → ℤ)
      (x : A (Labels (B.low c))) (y : A (Labels (B.high c))) :
    Arena.gradeQ p.split ((B.cut c).splice x y) =
      (L.cut c).splice (Arena.gradeQ (p.low c).split x) (Arena.gradeQ (p.high c).split y) := by
  exact (crossed p (B.cut c) (L.cut c) (H.cut c) (p.low c) (p.high c)).symm.gradeQ ..

lemma gradeK_cut {B L H : DigitBand ι} (p : B.Parts L H) (c : ι → ℤ)
      (x : A (Labels L)) (y : A (Labels H)) :
    Arena.gradeK (B.cut c).split (p.splice x y) =
      (p.high c).splice (Arena.gradeK (L.cut c).split x) (Arena.gradeK (H.cut c).split y) := by
  exact (crossed p (B.cut c) (L.cut c) (H.cut c) (p.low c) (p.high c)).gradeK ..

lemma gradeK_splice {B L H : DigitBand ι} (p : B.Parts L H) (c : ι → ℤ)
      (x : A (Labels (B.low c))) (y : A (Labels (B.high c))) :
    Arena.gradeK p.split ((B.cut c).splice x y) =
      (H.cut c).splice (Arena.gradeK (p.low c).split x) (Arena.gradeK (p.high c).split y) := by
  exact (crossed p (B.cut c) (L.cut c) (H.cut c) (p.low c) (p.high c)).symm.gradeK ..

variable {B L H D : DigitBand ι}

lemma crop_splice (p : B.Parts L H) (h : D ≤ B)
    (x : A (Labels L)) (y : A (Labels H))
    {M J : DigitBand ι}
    (l : (L.high D.lo).Parts M (L.high D.hi))
    (r : (H.high D.lo).Parts J (H.high D.hi))
    (s : D.Parts M J) :
    crop h (p.splice x y) =
      s.splice (Arena.gradeQ l.split (Arena.gradeK (L.cut D.lo).split x))
        (Arena.gradeQ r.split (Arena.gradeK (H.cut D.lo).split y)) := by
  rw [crop, gradeK_cut]
  exact (crossed (p.high D.lo) (finish h) l r s (p.high D.hi)).gradeQ ..

omit [Digit] [Arena.Facts] in
private lemma void_fits {L : DigitBand ι} {a b : ι → ℤ}
    (h : ∀ i, (L.high a i).len = (L.high b i).len) :
    (L.high a).Parts (radial 0) (L.high b) :=
  fun i => ⟨by simpa only [radial_apply, Region.len_radius, mul_zero, zero_add] using h i,
    by simp, fun _ => rfl⟩

lemma crop_splice_left (p : B.Parts L H) (h : D ≤ B) (k : D ≤ L)
    (x : A (Labels L)) (y : A (Labels H)) :
    crop h (p.splice x y) = crop k x := by
  have s : D.Parts D (radial 0) := fun _ => .right_zero (by simp)
  rw [crop_splice p h x y (finish k) (void_fits ?_) s, s.splice_left, crop]
  intro i
  have := (p.high D.lo i).1
  have := (p.high D.hi i).1
  have := (finish h i).1
  have := (finish k i).1
  omega

lemma crop_splice_right (p : B.Parts L H) (h : D ≤ B) (k : D ≤ H)
    (x : A (Labels L)) (y : A (Labels H)) :
    crop h (p.splice x y) = crop k y := by
  have s : D.Parts (radial 0) D := fun _ => .left_zero (by simp)
  rw [crop_splice p h x y (void_fits ?_) (finish k) s, s.splice_right, crop]
  intro i
  have := (p.high D.lo i).1
  have := (p.high D.hi i).1
  have := (finish h i).1
  have := (finish k i).1
  omega

end

lemma crop_grow (t : Therm) {B C D : DigitBand ι} (h : D ≤ C) (k : C ≤ B) (x : A (Labels C)) :
    crop (h.trans k) (grow t k x) = crop h x := by
  rw [grow, crop_splice_right _ _ (h.trans (le_tail k)),
    crop_splice_left _ _ h]

end BandLemmas

namespace Parts

variable [Digit] {A : Arena} {ι κ : Type} {B L H : DigitBand (ι ⊕ κ)}
    (p : B.Parts L H)
include p
open StateCross

omit [Digit] in
lemma inl : (B.pull Sum.inl).Parts (L.pull Sum.inl) (H.pull Sum.inl) := fun _ => p _
omit [Digit] in
lemma inr : (B.pull Sum.inr).Parts (L.pull Sum.inr) (H.pull Sum.inr) := fun _ => p _

lemma cross_stitch :
    Cross B.divide.toEquiv p.split p.inl.split p.inr.split L.divide.toEquiv H.divide.toEquiv := by
  intro m n j k
  funext i
  cases i <;> rfl

variable [Arena.Facts]

lemma gradeQ_stitch
    (x : A (Labels (B.pull Sum.inl))) (y : A (Labels (B.pull Sum.inr))) :
    Arena.gradeQ p.split (B.stitch x y) =
      L.stitch (Arena.gradeQ p.inl.split x) (Arena.gradeQ p.inr.split y) :=
  p.cross_stitch.gradeQ ..

lemma gradeK_stitch
    (x : A (Labels (B.pull Sum.inl))) (y : A (Labels (B.pull Sum.inr))) :
    Arena.gradeK p.split (B.stitch x y) =
      H.stitch (Arena.gradeK p.inl.split x) (Arena.gradeK p.inr.split y) :=
  p.cross_stitch.gradeK ..

end Parts

namespace BandLemmas

variable [Arena.Facts] [Digit] {A : Arena} {ι : Type}

lemma crop_stitch {κ : Type} {B C : DigitBand (ι ⊕ κ)} (h : C ≤ B)
      (l : C.pull Sum.inl ≤ B.pull Sum.inl) (r : C.pull Sum.inr ≤ B.pull Sum.inr)
      (x : A (Labels (B.pull Sum.inl))) (y : A (Labels (B.pull Sum.inr))) :
    crop h (B.stitch x y) = C.stitch (crop l x) (crop r y) := by
  rw [crop, Parts.gradeK_stitch, Parts.gradeQ_stitch]
  rfl

end BandLemmas

end OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand
