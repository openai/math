module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CropThrough

/-!
# Stitching and relabeling
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT

variable {ι κ : Type} [Digit] {A : Arena}

omit [Digit] in
lemma pull_mono (f : ι → κ) : Monotone (pull f) :=
  fun _ _ h i => h (f i)

section Stitch
variable (B : DigitBand (ι ⊕ κ))

lemma wMap_stitch : WMap₂ (B.stitch (A := A)) :=
  StateCross.wMap_post PreservesInterpolation.wMap_pack (PreservesInterpolation.wMap_run _)

lemma length_stitch
    (x : A (Labels (B.pull Sum.inl))) (y : A (Labels (B.pull Sum.inr))) :
    A.length (B.stitch x y) = A.length x + A.length y := by simp [stitch]

lemma sq_stitch
    (x x' : A (Labels (B.pull Sum.inl))) (y y' : A (Labels (B.pull Sum.inr))) :
    dist (B.stitch x y) (B.stitch x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  simp [stitch, sq_pack]

lemma dist_stitch
    (x x' : A (Labels (B.pull Sum.inl))) (y y' : A (Labels (B.pull Sum.inr))) :
    dist (B.stitch x y) (B.stitch x' y') ≤ dist x x' + dist y y' :=
  (dist_triangle _ (B.stitch x' y) _).trans (by simp [stitch])

lemma Parts.splice_stitch {B L H : DigitBand (ι ⊕ κ)} (p : B.Parts L H)
    (x : A (Labels (L.pull Sum.inl))) (x' : A (Labels (H.pull Sum.inl)))
    (y : A (Labels (L.pull Sum.inr))) (y' : A (Labels (H.pull Sum.inr))) :
    p.splice (L.stitch x y) (H.stitch x' y') =
      B.stitch (p.inl.splice x x') (p.inr.splice y y') :=
  (p.cross_stitch.pack ..).symm

variable [Finite ι] [Finite κ]

lemma stitch_anchor (s : ℝ) :
    B.stitch (A.anchor _ s) (A.anchor _ s) = A.anchor _ s := by
  rw [stitch, ← A.anchor_prod, A.run_anchor]

lemma steps_stitch (t : Therm) (c : ι ⊕ κ → ℤ) :
    B.steps A t c = B.stitch
      ((B.pull Sum.inl).steps A t (c ∘ Sum.inl))
      ((B.pull Sum.inr).steps A t (c ∘ Sum.inr)) := by
  rw [steps, ← stitch_anchor, ← stitch_anchor, Parts.splice_stitch]
  rfl

lemma step_stitch (t : Therm) (j : ℤ) :
    B.step A t j = B.stitch ((B.pull Sum.inl).step A t j) ((B.pull Sum.inr).step A t j) :=
  steps_stitch ..

lemma len_stitch (t : Therm)
    (x : A (Labels (B.pull Sum.inl))) (y : A (Labels (B.pull Sum.inr))) :
    B.len t (B.stitch x y) = (B.pull Sum.inl).len t x + (B.pull Sum.inr).len t y := by
  unfold len
  rw [step_stitch, length_stitch, length_stitch]
  ring

lemma grow_stitch (t : Therm) {B C : DigitBand (ι ⊕ κ)} (h : C ≤ B)
    (x : A (Labels (C.pull Sum.inl))) (y : A (Labels (C.pull Sum.inr))) :
    grow t h (C.stitch x y) =
      B.stitch (grow t (pull_mono Sum.inl h) x) (grow t (pull_mono Sum.inr h) y) := by
  rw [grow, ← stitch_anchor, ← stitch_anchor, Parts.splice_stitch, Parts.splice_stitch]
  rfl

end Stitch

section Relabel
variable {B L H : DigitBand κ}

namespace Parts

variable (p : B.Parts L H) (e : ι ≃ κ)

omit [Digit] in
lemma pull (p : B.Parts L H) (f : ι → κ) : (B.pull f).Parts (L.pull f) (H.pull f) :=
  fun i => p (f i)

lemma relabel_join (a : Labels (L.pull e)) (b : Labels (H.pull e)) :
    B.relabel e ((p.pull e).split.symm (a,b)) =
      p.split.symm (L.relabel e a, H.relabel e b) := by
  funext k
  obtain ⟨i,rfl⟩ := e.surjective k
  rw [relabel_apply]
  change (Word.split (p (e i))).symm (a i, b i) =
    (Word.split (p (e i))).symm (L.relabel e a (e i), H.relabel e b (e i))
  rw [relabel_apply, relabel_apply]

lemma relabel_comm (a : Labels (L.pull e)) (b : Labels (H.pull e)) :
    p.split ((B.relabel e).toEquiv ((p.pull e).split.symm (a,b))) =
      ((L.relabel e).toEquiv a, (H.relabel e).toEquiv b) :=
  p.split.eq_symm_apply.mp (p.relabel_join e a b)

lemma relabel_splice (x : A (Labels (L.pull e))) (y : A (Labels (H.pull e))) :
    run (B.relabel e).toEquiv ((p.pull e).splice x y) =
      p.splice (run (L.relabel e).toEquiv x) (run (H.relabel e).toEquiv y) := by
  rw [splice, splice, ← run_par, ← run_seq, ← run_seq]
  exact congrArg (run · (x ⊠ y)) (Equiv.ext fun _ => p.relabel_join e _ _)

end Parts

lemma crop_relabel [Arena.Facts] (e : ι ≃ κ) {C : DigitBand κ} (h : C ≤ B)
    (x : A (Labels (B.pull e))) :
    crop h (run (B.relabel e).toEquiv x) =
      run (C.relabel e).toEquiv (crop (pull_mono e h) x) := by
  rw [crop, Arena.gradeK_run _ _ _ _ _ ((B.cut C.lo).relabel_comm e),
    Arena.gradeQ_run _ _ _ _ _ ((finish h).relabel_comm e)]
  rfl

variable [Finite ι] [Finite κ] (e : ι ≃ κ)

lemma steps_relabel (B : DigitBand κ) (t : Therm) (c : κ → ℤ) :
    B.steps A t c = run (B.relabel e).toEquiv ((B.pull e).steps A t (c ∘ e)) := by
  refine (Eq.trans ((B.cut c).relabel_splice e (A.anchor _ t.l) (A.anchor _ t.u)) ?_).symm
  rw [A.run_anchor, A.run_anchor]
  rfl

lemma step_relabel (B : DigitBand κ) (t : Therm) (j : ℤ) :
    B.step A t j = run (B.relabel e).toEquiv ((B.pull e).step A t j) :=
  steps_relabel ..

lemma len_relabel (t : Therm) (x : A (Labels (B.pull e))) :
    B.len t (run (B.relabel e).toEquiv x) = (B.pull e).len t x := by
  unfold len
  rw [step_relabel e B, A.length_run, A.length_run]

lemma grow_relabel (t : Therm) {C : DigitBand κ} (h : C ≤ B)
    (x : A (Labels (C.pull e))) :
    grow t h (run (C.relabel e).toEquiv x) =
      run (B.relabel e).toEquiv (grow t (pull_mono e h) x) := by
  rw [grow, ← A.run_anchor ((B.low C.lo).relabel e).toEquiv,
    ← A.run_anchor ((B.high C.hi).relabel e).toEquiv,
    ← Parts.relabel_splice, ← Parts.relabel_splice]
  rfl

end Relabel

end OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand
