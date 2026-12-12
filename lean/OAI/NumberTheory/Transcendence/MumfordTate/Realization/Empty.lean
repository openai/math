module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Natural

/-!
# Naturality by slots

Given naturality of the empty realization rule (periods only),
naturality of any rule follows by checking each slot respects
pullback, shift and cross.
-/

@[expose] public section

open AlgebraicGeometry Matrix CategoryTheory MonoidalCategory

namespace OAI.NumberTheory.Transcendence.MumfordTate
open Groups Cell

def blankRule (K : IntermediateField ℚ ℂ) : FrameRule K Empty := ⟨Empty.elim⟩

/-- The empty rule (periods only) is natural. -/
class EmptyNatural : Prop where
  natural (K : IntermediateField ℚ ℂ) : (blankRule K).Natural

variable {K : IntermediateField ℚ ℂ} {I : Type*}

/-- Naturality for a frame operator over K. -/
structure FrameOp.Natural (K : IntermediateField ℚ ℂ) (A : FrameOp) : Prop where
  along {k l : Type} [Field k] [Field l] {u : k →+* l} {s : k →+* ℂ} {t : l →+* ℂ}
    {X : Cell (SchFT k)} {Y : Cell (SchFT l)} {i : ℤ}
    {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    (ht : LandsIn t K) (f : Along Y X (Sp.map u)) (h : t.comp u = s)
    (a : X.Frames s i m) (b : Y.Frames t i n) :
    f.pullMat h a.b b.b * (A.mat a).val = (A.mat b).val * f.pullMat h a.b b.b
  shift {k : Type} [Field k] {s : k →+* ℂ} {X : Cell (SchFT k)} {i j d : ℤ}
    {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    (hs : LandsIn s K) (h : d + j = i)
    (a : (X.shift d).Frames s i m) (b : X.Frames s j n) :
    shiftMat s h a.b b.b * (A.mat a).val = (A.mat b).val * shiftMat s h a.b b.b
  cross {k : Type} [Field k] {s : k →+* ℂ} {X Y : Cell (SchFT k)} {i j d : ℤ}
    {m n r : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    [DecidableEq r] [Fintype r]
    (hs : LandsIn s K) (h : i + j = d)
    (a : X.Frames s i m) (b : Y.Frames s j n) (c : (X ⊗ Y).Frames s d r) :
    crossMat s h a.b b.b c.b * (glTens (A.mat a, A.mat b)).val =
      (A.mat c).val * crossMat s h a.b b.b c.b

lemma FrameRule.Natural.of_slot [EmptyNatural] {R : FrameRule K I}
    (h : ∀ i, (R.slot i).Natural K) : R.Natural where
  along ht f e a b :=
    let d := (EmptyNatural.natural K).along ht f e a b
    ⟨d.rat, d.rat_dR, fun i => (h i).along ht f e a b⟩
  shift hs e a b :=
    let d := (EmptyNatural.natural K).shift hs e a b
    ⟨d.rat, d.rat_dR, fun i => (h i).shift hs e a b⟩
  cross hs e a b c :=
    let d := (EmptyNatural.natural K).cross hs e a b c
    ⟨d.rat, d.rat_dR, fun i => (h i).cross hs e a b c⟩

lemma FrameRule.natural_empty [IsEmpty I] [EmptyNatural] (R : FrameRule K I) :
    R.Natural :=
  .of_slot (isEmptyElim)

lemma FrameOp.Natural.mono {A : FrameOp} (h : A.Natural K)
    {L : IntermediateField ℚ ℂ} (e : L ≤ K) : A.Natural L where
  along ht := h.along (ht.mono e)
  shift hs := h.shift (hs.mono e)
  cross hs := h.cross (hs.mono e)

end OAI.NumberTheory.Transcendence.MumfordTate
