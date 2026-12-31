module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Drum.Stripe

/-!
# Reading out a tier after grading
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

/-- Certificate that grading by `d,e` takes `x` to `y` without norm loss. -/
def Transforms {α : Type*} [Add α] (d e x y : α) : Prop :=
  x + d = y + d ∧ y + d + e = y

variable {A : Alphabet}

namespace Drum

variable {S : Static} {C : Climate S}

private theorem Divides.merge {D : Drum A} {s : Side}
    {X T : Alphabet} {x : Port X D.core} {t : Port T (D.tier s)}
    (k : D.Divides x s t) (h : C.Valid) {u : ℝ} (hu : 0 ≤ u) :
    C.tag x u + C.tag (.left D.coarse D.fine) u =
      D.pairCore s (C.tag t u) (C.thermal _ (sel s u 0)) +
        C.tag (.left D.coarse D.fine) u := by
  cases s with
  | low =>
    change Port T D.coarse at t
    change _ = C.tag t u ⋈ₛ C.thermal D.fine u + _
    rw [Packed.merge k h hu, Climate.tag_trans, ← weave_zero, tag_left, thermal_weave h,
      weave_add, weave_add, add_zero, zero_add]
  | high =>
    change Port T D.fine at t
    change _ = C.thermal D.coarse 0 ⋈ₛ C.tag t u + _
    rw [ViaFine.merge k h hu, h.thermal_zero, tag_left, weave_add, add_zero, zero_add]

def raise (D : Drum A) (s : Side) (C : Climate S) (R : Alphabet) :=
  D.track C s R D.amp 0

def descend (D : Drum A) (s : Side) (C : Climate S) (R : Alphabet) :=
  D.track C s R (-D.amp) (-0)

theorem transforms_stack {D : Drum A} {s : Side} (h : C.Valid)
    {R : Alphabet} {x : S.Flag (D.bank s R)} (hx : Placed C x) (u v : ℝ) :
    let y := D.stack s C x u v
    Transforms (D.raise s C R) (D.descend s C R) y y :=
  ⟨rfl, stack_cancel D h s R hx ..⟩

theorem transforms_track {D : Drum A} {s : Side} (h : C.Valid)
    {R : Alphabet} (u v : ℝ) :
    let y := D.track C s R u v
    Transforms (D.raise s C R) (D.descend s C R) y y := by
  rw [D.track_stack h]
  exact transforms_stack h (placed_thermal ..) ..

private theorem Divides.transforms {D : Drum A} {s : Side} {X T : Alphabet}
    {x : Port X D.core} {t : Port T (D.tier s)}
    (k : D.Divides x s t) (h : C.Valid) (hu : 0 ≤ D.amp)
    (R : Alphabet) (v : ℝ) :
    Transforms (D.raise s C R) (D.descend s C R)
      (S.run (.left A R) (S.run D.mount (C.tag x D.amp ⋈ₛ C.thermal D.bonus v)))
      (D.stack s C (C.tag (t.trans (.left _ R)) D.amp) (sel s D.amp 0) v) := by
  refine ⟨?_, (transforms_stack h (placed_tag h ..) ..).2⟩
  rw [Climate.tag_trans, ← weave_zero, ← weave_zero, D.stack_split, raise, track,
    weave_add, weave_add, stripe, h.thermal_zero, ← Rack.run_add, ← Rack.run_add,
    weave_add, weave_add, ← tag_left, k.merge h hu]

end Drum

namespace Texture

variable {D : Drum A} {s : Side} {L : Mill} {J : Type}
variable (T : Texture L D s J)

open Classical in
def boost (j : J) : ℝ := if T.Plus j then D.amp else 0

def step (C : Climate L.S) {R : Alphabet} (j : J)
    (x : L.S.Flag (D.bank s R)) : L.S.Flag (A.prod R) :=
  D.stack s C x (sel s D.amp 0) (T.boost j)

lemma tag_weave {C : Climate L.S} (h : C.Valid) (b j i) :
    T.tag C b j i = L.S.run D.mount
      (C.tag (T.read b j i) D.amp ⋈ₛ C.thermal D.bonus (T.boost j)) := by
  classical
  unfold tag Stroke.tag stroke boost Drum.extra Drum.tag
  rw [Climate.tag_trans, Climate.tag_trans, Climate.tag_trans,
    tag_right, ← weave_zero]
  split
  · rw [← Rack.run_add, weave_add, add_zero, zero_add]
  · rw [h.thermal_zero, add_zero]

lemma transforms_tag {b j i} {X : Alphabet} {t : Port X (D.tier s)}
    (k : D.Divides (T.read b j i) s t) {C : Climate L.S}
    (h : C.Valid) (hu : 0 ≤ D.amp) (R : Alphabet) :
    Transforms (D.raise s C R) (D.descend s C R)
      (L.S.run (.left A R) (T.tag C b j i))
      (T.step C j (C.tag (t.trans (.left _ R)) D.amp)) := by
  rw [T.tag_weave h]
  exact k.transforms h hu R _

lemma step_add {C : Climate L.S} (h : C.Valid)
    {R : Alphabet} (j : J) (x y : L.S.Flag (D.bank s R)) :
    T.step C j x + D.stack s C y 0 0 = T.step C j (x + y) := by
  rw [step, step, D.stack_add _ h, add_zero, add_zero]

end Texture
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
