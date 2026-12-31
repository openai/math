module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Braid

/-!
# Two-tier temperature sheet

Reference heater, full cooling and coarse grading.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Drum

variable {S : Static} {A : Alphabet} (D : Drum A) (C : Climate S)

/-- Temperature sheet: coarse and fine temperatures. -/
def stripe (u v : ℝ) : S.Flag A :=
  S.run D.mount ((C.thermal D.coarse u ⋈ₛ C.thermal D.fine v) ⋈ₛ C.thermal D.bonus u)

/-- Extended sheet. -/
def track (s : Side) (R : Alphabet) (u v : ℝ) : S.Flag (A.prod R) :=
  D.stripe C u v ⋈ₛ C.thermal R (sel s u v)

variable {C} (h : C.Valid)
include h

lemma stripe_add (u v u' v' : ℝ) :
    D.stripe C u v + D.stripe C u' v' = D.stripe C (u+u') (v+v') := by
  simp only [stripe, ← Rack.run_add, weave_add, h.thermal_add]

lemma stripe_zero : D.stripe C 0 0 = 0 := by
  simp only [stripe, h.thermal_zero, weave_zero_zero, Rack.run_zero]

lemma stripe_scale (u v : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    (D.stripe C u v).scale k = D.stripe C (k*u) (k*v) := by
  simp only [stripe, ← Rack.run_scale, weave_scale, thermal_scale h _ hk]

lemma stripe_full (u : ℝ) :
    D.stripe C u u = C.tag D.mount u := by
  rw [stripe, ← thermal_weave h, ← thermal_weave h]; rfl

lemma stripe_coarse (u : ℝ) :
    D.stripe C u 0 = C.tag (D.root.trans D.mount) u := by
  rw [stripe, h.thermal_zero, Climate.tag_trans, root, tag_prod h, tag_left, Climate.tag_refl]

lemma full_eq : D.full C = D.stripe C D.amp D.amp := (D.stripe_full h _).symm

lemma cold_eq : D.cold C = D.stripe C (-D.amp) (-D.amp) := (D.stripe_full h _).symm

lemma low_eq : D.low C = D.stripe C D.amp 0 := (D.stripe_coarse h _).symm

lemma placed_stripe (u v : ℝ) : Placed C (D.stripe C u v) :=
  .run h _ (.weave h (.weave h (placed_thermal ..) (placed_thermal ..)) (placed_thermal ..))

variable (s : Side) (R : Alphabet)

lemma track_zero : D.track C s R 0 0 = 0 := by
  cases s <;> simp only [track, sel, D.stripe_zero h, h.thermal_zero, weave_zero_zero]

lemma track_add (u v u' v' : ℝ) :
    D.track C s R u v + D.track C s R u' v' =
      D.track C s R (u+u') (v+v') := by
  cases s <;> simp only [track, sel, weave_add, D.stripe_add h, h.thermal_add]

lemma track_scale (u v : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    (D.track C s R u v).scale k = D.track C s R (k*u) (k*v) := by
  cases s <;> simp only [track, sel, weave_scale, D.stripe_scale h _ _ hk, thermal_scale h _ hk]

lemma track_opposite (u v : ℝ) :
    D.track C s R u v + D.track C s R (-u) (-v) = 0 := by
  rw [D.track_add h, add_neg_cancel, add_neg_cancel, D.track_zero h]

lemma placed_track (u v : ℝ) : Placed C (D.track C s R u v) :=
  .weave h (placed_stripe D h ..) (placed_thermal ..)

omit h in
private lemma stack_stripe (z : S.Flag R) (u v : ℝ) :
    D.stack s C (C.thermal (D.tier s) (sel s u v) ⋈ₛ z) (sel s v u) u =
      D.stripe C u v ⋈ₛ z := by
  rw [D.stack_split]
  cases s <;> rfl

lemma track_stack (u v : ℝ) :
    D.track C s R u v =
      D.stack s C (C.thermal (D.bank s R) (sel s u v)) (sel s v u) u := by
  rw [thermal_weave h, stack_stripe]; rfl

omit h in
lemma stripe_stack (u v : ℝ) :
    S.run (.left _ R) (D.stripe C u v) =
      D.stack s C (C.tag (.left (D.tier s) R) (sel s u v)) (sel s v u) u := by
  rw [tag_left, stack_stripe, weave_zero]

/-- Grading by a track fixes any stack with embedded active flag. -/
lemma stack_cancel {x : S.Flag (D.bank s R)} (hx : Placed C x)
    (u v e f : ℝ) :
    D.stack s C x u v + D.track C s R e f + D.track C s R (-e) (-f)
      = D.stack s C x u v := by
  have ha : sel s (-e) (-f) = -sel s e f := by cases s <;> rfl
  have hb : sel s (-f) (-e) = -sel s f e := by cases s <;> rfl
  rw [D.track_stack h, D.track_stack h, D.stack_add _ h, D.stack_add _ h, ha, hb,
    add_neg_cancel_right, add_neg_cancel_right, hx.cancel h]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Drum
