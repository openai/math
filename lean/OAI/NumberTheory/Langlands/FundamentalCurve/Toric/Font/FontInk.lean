module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Font.FontState
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Font.FontTag

/-!
# Ideal Ink from lifted readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link
open scoped Ac Reg

namespace Font
variable {A B C D : Type}
variable [Finite A] [Finite B] [Finite C] [Finite D]
variable [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]

open EN Real ProbabilityTheory

variable {R : Arith} [Coherent R] [NeutralTensor R] {X Y Z : Reg R}
  [HaveSys] {N : Sky finiteKit R} (G : GLift N) (t : PosReal)

def paint (p : Leaf (seat G t) A X) (g : A → B) : Score X.Cut :=
  showOn G t p (stain N.gen g)

variable (rate : HasRate N.gen 1)
variable (p : Leaf (seat G t) A X)

include rate in
lemma radius_eq (g : A → B) (hg : Fair g) :
    radius (paint G t p g)^2 = volumeRate t.val B := by
  rw [radius, paint, ← shows_zero G t p, shows_d2_sq, dist_stain_zero _ rate _ hg]
  rfl

omit [Finite B] [Finite C] [Nonempty B] [Nonempty C] [HaveSys] in
private lemma fuzz_scale (g : A → B) (h : A → C) :
    fuzz t.val g h = √t.val * fuzz 1 g h := by
  rw [fuzz, fuzz, one_mul, one_mul, mul_add, sqrt_mul t.prop.le, sqrt_mul t.prop.le]

variable [ReadingComparisonResults] [N.Good]

include rate in
lemma bound (g : A → B) (h : A → C) (hg : Fair g) (hh : Fair h) :
    (paint G t p g).d2 (paint G t p h) ≤ fuzz t.val g h := by
  rw [fuzz_scale, paint, paint, ← sqrt_sq (Score.d2_nonneg ..), shows_d2_sq,
      sqrt_mul t.prop.le, sqrt_sq dist_nonneg]
  exact mul_le_mul_of_nonneg_left (dist_stain _ rate _ _ hg hh) (sqrt_nonneg _)

variable [G.Sound]

def rawInk (rate : HasRate N.gen 1) : RawInk (seat G t) where
  w := t.val
  pos := t.prop
  f := paint G t
  mist _ _ := shows_mist ..
  radius_eq := radius_eq G t rate
  radius_le p g := by
    by_cases h : Fair g
    · exact (radius_eq G t rate p g h).le
    rw [paint, stain_no _ h, shows_zero, radius]
    simpa using volumeRate_nonneg t.prop.le _
  free p g := shows_free _ _ _ (height_line (N.world Empty.elim) g 1)
  opp p g :=
    ⟨_, shows_free _ _ _ (height_line (N.world Empty.elim) g (-1)), shows_mist ..,
      shows_add_zero _ _ _ (stain_add ..)⟩
  via p q g e := by
    rw [paint, paint, shows_go, stain_push]
  after p q g := by
    rw [paint, paint, ← shows_zero G t q, shows_tensor]
    exact congrArg _ (stain_after _ _)
  tensor p q g h hg hh := by
    rw [paint, paint, paint, shows_tensor]
    exact congrArg _ (stain_tensor _ _ _ hg hh)
  diff _ _ _ := shows_diff ..
  bound p g h := bound G t rate p g h
end Font
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
