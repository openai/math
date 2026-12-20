module
public import OAI.NumberTheory.RankCircuits.Ukulele.Tuning

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Uke Igneous NSA Growth HX ScaleSeq
set_option synthInstance.maxSize 4096
variable (z : Archive)

variable {A B : ActiveMat z.E}

/-- Total action by fractions on Tuned. -/
def soundboard (A : ActiveMat z.E) : (z.main.X hiSlot).End :=
  if h : z.Tuned A then
    ((z.chords.root (z.tuning A)).inv (z.tuning_bijective h)).comp
      (z.chords.play (z.tuning A • A))
  else 0

@[legal] theorem legal_soundboard : Legal z.soundboard := by
  unfold soundboard
  legal

theorem soundboard_strike (h : z.Tuned A) : z.chords.Strike A (z.soundboard A) := by
  have c := z.tuning_clears A
  rw [soundboard,dite_eq_left h]
  refine ⟨_,c.whole,c.integral,Hom.isUnit_iff.mpr (z.tuning_bijective h),?_⟩
  ext; simp

theorem soundboard_zero : z.soundboard 0 = 0 := by
  have e : NF.price (0 : ActiveMat z.E) = 0 := by
    have i : HFinite (Active z.E) := inferInstance
    standardize with i; exact rowPrice_zero
  rw [(z.soundboard_strike (z.tuned (A := 0) (by trop))).eq_play
    (by standardize; exact integral_zero),z.chords_zero]

theorem soundboard_one : z.soundboard 1 = 1 :=
  ((z.soundboard_strike (z.tuned (NF.audition_one z.k).mod)).eq_play
    (by standardize; exact @Square.integral_one _ _ (_) (_))).trans z.chords_one

theorem soundboard_add (a : heightS.Mod (NF.price A)) (b : heightS.Mod (NF.price B)) :
    z.soundboard (A+B) = z.soundboard A + z.soundboard B :=
  (z.soundboard_strike (z.tuned_add a b)).unique
    ((z.soundboard_strike (z.tuned a)).add (z.soundboard_strike (z.tuned b)))

theorem soundboard_mul (a : heightS.Mod (NF.price A)) (b : heightS.Mod (NF.price B)) :
    z.soundboard (A*B) = z.soundboard A * z.soundboard B :=
  (z.soundboard_strike (z.tuned_mul a b)).unique
    ((z.soundboard_strike (z.tuned a)).mul (z.soundboard_strike (z.tuned b)))

theorem soundboard_full (h : z.Tuned A) (f : NF.Full A) : (z.soundboard A).Bijective := by
  rw [soundboard,dite_eq_left h]
  exact (Hom.inv_bijective _).comp (z.tuning_full h f)

/-- Totalized as automorphisms for full Tuned. -/
def instrument (A : ActiveMat z.E) : (z.main.X hiSlot).Aut :=
  if h : z.Tuned A ∧ NF.Full A then ⟨_,z.soundboard_full h.1 h.2⟩ else 1

@[legal] theorem legal_instrument : Legal z.instrument := by
  have f : Legal (fun A : ActiveMat z.E => NF.Full A) := by
    apply IsPredicate.legal
    unfold IsPredicate
    standardize; exact ⟨_,fun _ => Iff.rfl⟩
  unfold instrument
  legal

theorem instrument_hom (h : NF.Audition A) : (z.instrument A).hom = z.soundboard A := by
  rw [instrument,dite_eq_left ⟨z.tuned h.mod,h.full⟩]

end OAI.NumberTheory.RankCircuits.Archive
