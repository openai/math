module

public import OAI.NumberTheory.Transcendence.Geo.SA.FrameReverse

/-! # Effective perfection of frames

The goal (`model F`) is to construct a perfect replacement, in the
sense of a degreewise finite effective frame, with an effective weak
equivalence from the original effective frame. This is invariant
under effective weak equivalences (`perf_left` and `perf_right`).

* Cone triangle: if two objects admit such replacements then so does
  the third.
* Short exact sequence: if endpoints perfect then so is the middle.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Effective.FramePerf
open CategoryTheory Betti Frame

noncomputable def model (F : Frame) [CoReps F] : ETask :=
  SOME (G : Frame) [GenReps G] [CoReps G] (f : F ⟶ G),
    ensureE (Weak f) (frData G ∧ₑ frFin G ∧ₑ frMap f)

lemma perf_self :
    Can (EFR F, frFin F ⟶ₑ model F) := by
  eff_intro' F +_
  eff_use F
  eff_use inferInstance
  eff_use inferInstance
  eff_use 𝟙 F
  eff_split
  · eff
  · exact weak_id F

lemma perf_left :
    Can (ALL (F G : Frame) [CoReps F] [CoReps G] (f : F ⟶ G) (_ : Weak f),
      frMap f ⟶ₑ model G ⟶ₑ model F) := by
  eff_intro' F G f hf +_ +modG
  eff_obtain H _ _ g hg := modG
  eff_use H
  eff_use inferInstance
  eff_use inferInstance
  eff_use f ≫ g
  eff_split
  · eff
  · exact hf.comp hg

lemma perf_right :
    Can (EFR F G, ALL (f : F ⟶ G) (_ : Weak f),
      frMap f ⟶ₑ model F ⟶ₑ model G) := by
  eff_intro' F G f hf +_ +_
  eff_obtain g hg := reverse F G f hf
  · eff
  · eff
  · eff
  eff_apply perf_left G F g hg.1 <;> eff

lemma perf_shift :
    Can (ALL (F : Frame) [CoReps F], model F ⟶ₑ INPUT n, model (shift F n)) := by
  eff_intro' F +modF n
  eff_obtain G _ _ f hf := modF
  eff_use shift G n
  eff_use inferInstance
  eff_use inferInstance
  eff_use shiftMap f n
  eff_split
  · eff
  · exact hf.shiftMap n

lemma perf_unshift :
    Can (ALL (F : Frame) [CoReps F], INPUT n, model (shift F n) ⟶ₑ model F) := by
  eff_intro' F n +_
  eff_apply perf_left F _ (cancelShift F n) (weak_cancelShift F n)
  · eff
  eff_apply perf_shift <;> eff

lemma perf_cone :
    Can (EFR F G, ALL f : F ⟶ G, frMap f ⟶ₑ
      model F ⟶ₑ model G ⟶ₑ model (cone f)) := by
  eff_intro' F G f +_ +modF +modG
  eff_obtain H _ _ a ha := modF
  eff_obtain b hb := reverse F H a ha
  · eff
  · eff
  · eff
  eff_apply perf_right _ _
    (cone.map (b ≫ f) f (𝟙 G) b (by simp))
    (weak_cone_map _ _ (weak_id G) hb.1 _)
  · eff
  · eff
  · eff
  eff_obtain K _ _ g hg := modG
  eff_use cone ((b ≫ f) ≫ g)
  eff_use inferInstance
  eff_use inferInstance
  eff_use cone.map _ _ g (𝟙 H) (by simp)
  eff_split
  · eff
  · exact weak_cone_map _ _ hg (weak_id H) _

/-- For the triangle F → G → Cone, obtain perfection of F from
G and Cone. Namely, the cone of G → Cone is weakly equivalent
to a shift of F. -/
lemma perf_first :
    Can (EFR F G, ALL f : F ⟶ G, frMap f ⟶ₑ
      model G ⟶ₑ model (cone f) ⟶ₑ model F) := by
  eff_intro' F G f +_ +_ +_
  eff_apply perf_unshift F (-1)
  · eff
  eff_apply perf_right _ _ (exact_connecting f).arrow (exact_connecting f).weak
  · eff
  · eff
  · eff
  eff_apply perf_cone <;> eff

/-- For the triangle F → G → Cone, obtain perfection of G from F
and Cone. -/
lemma perf_middle :
    Can (EFR F G, ALL f : F ⟶ G, frMap f ⟶ₑ
      model F ⟶ₑ model (cone f) ⟶ₑ model G) := by
  eff_intro' F G f +_ +_ +_
  eff_apply perf_first _ _ (cone.inclusion f)
  · eff
  · eff
  · eff
  · eff
  eff_apply perf_left _ _ (exact_connecting f).arrow (exact_connecting f).weak
  · eff
  eff_apply perf_shift <;> eff

lemma perf_exact :
    Can (EFR F G H, ALL (f : F ⟶ G) (g : G ⟶ H) (_ : Exact f g),
      frMap f ⟶ₑ frMap g ⟶ₑ model F ⟶ₑ model H ⟶ₑ model G) := by
  eff_intro' F G H f g s +_ +_ +_ +_
  eff_apply perf_middle F G f
  · eff
  · eff
  · eff
  · eff
  eff_apply perf_left _ _ s.arrow s.weak <;> eff

end OAI.NumberTheory.Transcendence.Effective.FramePerf
