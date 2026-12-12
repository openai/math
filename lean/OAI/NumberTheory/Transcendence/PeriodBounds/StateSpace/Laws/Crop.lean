module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Base
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests

/-!
# Finite ribbons, *Arithmetic estimates* §E.1 — law statements

In this folder, classes breaking up the API and claims.
Parameters `A t ι` contextualize individual laws.
Top-level Facts classes are closed assembly targets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace DigitBand

class CropLaw : Prop where
  isometry_grow [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι]
      (t : Therm) {B C : DigitBand ι} (h : C ≤ B) :
    Isometry (grow (A := A) t h)
  grow_self [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι]
      (t : Therm) {B : DigitBand ι} (x : A (Labels B)) :
    grow t le_rfl x = x
  grow_grow [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι]
      (t : Therm) {B C D : DigitBand ι} (h : D ≤ C) (k : C ≤ B) (x : A (Labels D)) :
    grow t k (grow t h x) = grow t (h.trans k) x
  wMap_grow [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι]
      (t : Therm) {B C : DigitBand ι} (h : C ≤ B) :
    WMap (grow (A := A) t h)
  grow_steps [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι]
      {B C : DigitBand ι} (h : C ≤ B) (t : Therm)
      (c : ι → ℤ) (cl : C.lo ≤ c) (cr : c ≤ C.hi) :
    grow t h (C.steps A t c) = B.steps A t c
  crop_self [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι]
      {B : DigitBand ι} (x : A (Labels B)) :
    crop le_rfl x = x
  dist_crop [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι]
      {B C : DigitBand ι} (h : C ≤ B) (x y : A (Labels B)) :
    dist (crop h x) (crop h y) ≤ dist x y
  crop_grow [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι]
      (t : Therm) {B C D : DigitBand ι} (h : D ≤ C) (k : C ≤ B) (x : A (Labels C)) :
    crop (h.trans k) (grow t k x) = crop h x
  crop_steps [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι]
      {B C : DigitBand ι} (h : C ≤ B) (t : Therm) (c : ι → ℤ) :
    crop h (B.steps A t c) = C.steps A t c
  crop_step [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι]
      {B C : DigitBand ι} (h : C ≤ B) (t : Therm) (j : ℤ) :
    crop h (B.step A t j) = C.step A t j
  length_steps [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι]
      (B : DigitBand ι) (t : Therm) (c : ι → ℤ) :
    A.length (B.steps A t c) =
      t.l * width (Labels B) + t.width * width (Labels (B.high c))
  length_step [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι]
      (B : DigitBand ι) (t : Therm) (j : ℤ) :
    A.length (B.step A t j) =
      t.l * width (Labels B) + t.width * width (Labels (B.high (fun _ => j)))
  caps_crop [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι]
      {B C : DigitBand ι} (h : C ≤ B) {x : A (Labels B)}
      {l u : ℝ} (hx : Arena.Caps l u x) : Arena.Caps l u (crop h x)
  crop_stitch [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι]
      {κ : Type} [Finite κ] {B C : DigitBand (ι ⊕ κ)} (h : C ≤ B)
      (l : C.pull Sum.inl ≤ B.pull Sum.inl) (r : C.pull Sum.inr ≤ B.pull Sum.inr)
      (x : A (Labels (B.pull Sum.inl))) (y : A (Labels (B.pull Sum.inr))) :
    crop h (B.stitch x y) = C.stitch (crop l x) (crop r y)
  gradeQ_splice [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι]
      {B L H : DigitBand ι} (p : B.Parts L H) (c : ι → ℤ)
      (x : A (Labels (B.low c))) (y : A (Labels (B.high c))) :
    Arena.gradeQ p.split ((B.cut c).splice x y) =
      (L.cut c).splice (Arena.gradeQ (p.low c).split x) (Arena.gradeQ (p.high c).split y)
  gradeQ_cut [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι]
      {B L H : DigitBand ι} (p : B.Parts L H) (c : ι → ℤ)
      (x : A (Labels L)) (y : A (Labels H)) :
    Arena.gradeQ (B.cut c).split (p.splice x y) =
      (p.low c).splice (Arena.gradeQ (L.cut c).split x) (Arena.gradeQ (H.cut c).split y)
  gradeK_splice [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι]
      {B L H : DigitBand ι} (p : B.Parts L H) (c : ι → ℤ)
      (x : A (Labels (B.low c))) (y : A (Labels (B.high c))) :
    Arena.gradeK p.split ((B.cut c).splice x y) =
      (H.cut c).splice (Arena.gradeK (p.low c).split x) (Arena.gradeK (p.high c).split y)
  gradeK_cut [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι]
      {B L H : DigitBand ι} (p : B.Parts L H) (c : ι → ℤ)
      (x : A (Labels L)) (y : A (Labels H)) :
    Arena.gradeK (B.cut c).split (p.splice x y) =
      (p.high c).splice (Arena.gradeK (L.cut c).split x) (Arena.gradeK (H.cut c).split y)

class TailLaw : Prop where
  splitLow_swap [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {B L H : DigitBand ι} (p : B.Parts L H) (x : A (Labels B))
      (e : Equiv.Perm (Labels B × Labels L)) (f g : Equiv.Perm (Labels L))
      (he : ∀ a b z, e (p.split.symm (a,b), z) = (p.split.symm (g z,b), f a)) :
    p.SplitsLow t x (dist (run e (x ⊠ A.anchor _ t.l)) (x ⊠ A.anchor _ t.l))
  splitLow_grade [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {B L H : DigitBand ι} {p : B.Parts L H} {x : A (Labels B)} {δ : ℝ}
      (h : p.SplitsLow t x δ) :
    dist x (p.splice (A.anchor _ t.l) (Arena.gradeK p.split x)) ≤ 2 * δ
  splits_gradeQ [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {B L H : DigitBand ι} (p : B.Parts L H) {c : ι → ℤ} {s : Tail}
      {x : A (Labels B)} {δ : ℝ} (h : (B.cut c).Splits t s x δ) :
    (L.cut c).Splits t s (Arena.gradeQ p.split x) δ
  splitHigh_swap [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {B L H : DigitBand ι} (p : B.Parts L H) (x : A (Labels B))
      (e : Equiv.Perm (Labels B × Labels H)) (f g : Equiv.Perm (Labels H))
      (he : ∀ a b z, e (p.split.symm (a,b), z) = (p.split.symm (a,g z), f b)) :
    p.SplitsHigh t x (dist (run e (x ⊠ A.anchor _ t.u)) (x ⊠ A.anchor _ t.u))
  splitHigh_grade [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {B L H : DigitBand ι} {p : B.Parts L H} {x : A (Labels B)} {δ : ℝ}
      (h : p.SplitsHigh t x δ) :
    dist x (p.splice (Arena.gradeQ p.split x) (A.anchor _ t.u)) ≤ 2 * δ
  splits_gradeK [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {B L H : DigitBand ι} (p : B.Parts L H) {c : ι → ℤ} {s : Tail}
      {x : A (Labels B)} {δ : ℝ} (h : (B.cut c).Splits t s x δ) :
    (H.cut c).Splits t s (Arena.gradeK p.split x) δ
  splits_crop [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {B C : DigitBand ι} (k : C ≤ B) {c : ι → ℤ} {s : Tail}
      {x : A (Labels B)} {δ : ℝ} (h : (B.cut c).Splits t s x δ) :
    (C.cut c).Splits t s (crop k x) δ
  split_crop [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {B C : DigitBand ι} (k : C ≤ B) {j : ℤ} {s : Tail}
      {x : A (Labels B)} {δ : ℝ} (h : B.Split t s j x δ) :
    C.Split t s j (crop k x) δ
  body_splits [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {B L H : DigitBand ι} (p : B.Parts L H) (s : Tail) {δ : ℝ} (h : 0 ≤ δ) :
    StateHull {x : A (Labels B) | p.Splits t s x δ}
  dist_grow_crop [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {B C : DigitBand ι} (k : C ≤ B) {x : A (Labels B)} {δ ε : ℝ}
      (hl : (B.cut C.lo).SplitsLow t x δ)
      (hh : (B.cut C.hi).SplitsHigh t x ε) :
    dist x (grow t k (crop k x)) ≤ 2 * δ + 2 * ε
  splitsLow_grow [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {B C : DigitBand ι} (k : C ≤ B) (x : A (Labels C)) {c : ι → ℤ}
      (hc : c ≤ C.lo) :
    (B.cut c).SplitsLow t (grow t k x) 0
  splitsLow_weaken [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {B : DigitBand ι} {x : A (Labels B)} {c d : ι → ℤ} {δ : ℝ}
      (h : (B.cut c).SplitsLow t x δ) (le : d ≤ c) :
    (B.cut d).SplitsLow t x δ
  splitsHigh_grow [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {B C : DigitBand ι} (k : C ≤ B) (x : A (Labels C)) {c : ι → ℤ}
      (hc : C.hi ≤ c) :
    (B.cut c).SplitsHigh t (grow t k x) 0
  splitsHigh_weaken [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {B : DigitBand ι} {x : A (Labels B)} {c d : ι → ℤ} {δ : ℝ}
      (h : (B.cut c).SplitsHigh t x δ) (le : c ≤ d) :
    (B.cut d).SplitsHigh t x δ

class DiameterLaw : Prop where
  dist_anchor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold]
      (t : Therm) {X : Type} [AddCommGroup X] [Alphabet X] {x : A X}
      (h : Arena.Caps t.l t.u x) (s : t.Span) :
    dist x (A.anchor X s) ≤ t.width * Real.sqrt (width X)
  defect_diameter [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold]
      (t : Therm) {X : Type} [AddCommGroup X] {x y : A X}
      (hx : Arena.Caps t.l t.u x) (hy : Arena.Caps t.l t.u y) :
    Arena.D x y ≤ t.width * width X
  defect_zero [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold]
      (t : Therm) {X : Type} [AddCommGroup X] [Alphabet X] {x : A X}
      (hx : Arena.Caps t.l t.u x) :
    Arena.D (A.anchor X t.l) x = 0 ∧ Arena.D x (A.anchor X t.u) = 0

class TailBoundLaw : Prop where
  tail_bounds [Digit] {ι : Type} [Finite ι] (w : ℝ) (a : Bond) :
    ∃ K : ℝ, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {B : DigitBand ι} {x : A (Labels B)}, Arena.Caps t.l t.u x → ∀ j,
      (B.Tails t a .low j x → B.len t x ≤ B.len t (B.step A t j) + K) ∧
      (B.Tails t a .high j x → B.len t (B.step A t j) - K ≤ B.len t x) ∧
      (B.Tails t a .low j x → B.Tails t a .high j x → dist x (B.step A t j) ≤ K)

export CropLaw (isometry_grow grow_self grow_grow wMap_grow grow_steps crop_self dist_crop
  crop_grow crop_steps crop_step length_steps length_step
  caps_crop crop_stitch gradeQ_splice gradeQ_cut gradeK_splice gradeK_cut)
export TailLaw (splitLow_swap splitLow_grade splits_gradeQ splitHigh_swap splitHigh_grade
  splits_gradeK splits_crop split_crop body_splits dist_grow_crop splitsLow_grow
  splitsLow_weaken splitsHigh_grow splitsHigh_weaken)
export DiameterLaw (dist_anchor)
export TailBoundLaw (tail_bounds)

class CropFacts : Prop where
  cropLaw : CropLaw
  tailLaw : TailLaw
  diameterLaw : DiameterLaw
  tailBoundLaw : TailBoundLaw

attribute [instance] CropFacts.cropLaw CropFacts.tailLaw CropFacts.diameterLaw
  CropFacts.tailBoundLaw

end DigitBand
end OAI.NumberTheory.Transcendence.PeriodBounds
