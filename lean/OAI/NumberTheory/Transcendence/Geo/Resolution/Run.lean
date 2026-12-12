module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Scene
import OAI.NumberTheory.Transcendence.Geo.Resolution.Algorithm

/-!
# Principalization and its gentle variant

Existence of a finite sequence of smooth blowups principalizing a
given ideal sheaf compatibly with a border, over any characteristic
zero field. Each step divides the controlled ideal by the exceptional
ideal once; the end condition says that only exceptional factors remain.

In the gentle variant we leave points alone wherever one element of
the ideal would already give a smooth divisor transverse to the border;
at the end this holds everywhere.

The centers have an auxiliary property in either variant. Away
from the border, if the algorithm hits a point where the ideal
already defines a smooth subscheme, the center must agree with
this subscheme there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {X Y : Scene k} {gentle : Prop} {I : X.X.IdealSheafData}

/-- Point where no more steps are necessary. -/
def Scene.Good (X : Scene k) (gentle : Prop) (I : X.X.IdealSheafData) (x : X.X) : Prop :=
  I.stalk x = ⊤ ∨
    (gentle ∧ ∃ t : (X.place x).A, t ∈ I.stalk x ∧ Meets (X.border x) ∅ (van t) 1)

lemma Scene.good_normal (x : X.X) :
    X.Good False I x ↔ I.stalk x = ⊤ := by simp [Good]

namespace Step

variable (s : Step X Y)

/-- The exceptional ideal. -/
def exceptional : Y.X.IdealSheafData := s.C.comap s.f

/-- Controlled transform with marking one. -/
def transform (I : X.X.IdealSheafData) : Y.X.IdealSheafData :=
  (I.comap s.f).quotBy s.exceptional

lemma exceptional_stalk (y : Y.X) :
    s.exceptional.stalk y = (s.move y).E := stalk_comap ..

lemma exceptional_wall : Y.wall X.n = s.exceptional := by
  rw [s.walls, Scene.newWall, ite_eq_left rfl]
  rfl

lemma transform_stalk (I : X.X.IdealSheafData) (y : Y.X) :
    (s.transform I).stalk y = (s.move y).strict (I.stalk (s.f y)) := by
  rw [transform, stalk_quotBy _ s.exceptional.fg, stalk_comap, exceptional_stalk]
  rfl

lemma le_transform : I.comap s.f ≤ s.transform I := by
  rw [le_iff_stalk]
  intro y
  rw [transform_stalk, stalk_comap]
  exact (s.move y).map_le_strict

lemma map_factor (le : I ≤ s.C) :
    I.comap s.f = s.exceptional * s.transform I :=
  ext_stalk fun y => by
    rw [stalk_mul, exceptional_stalk, transform_stalk, stalk_comap]
    exact (s.move y).map_eq (stalk_mono le (s.f y))

structure Suitable (gentle : Prop) (I : X.X.IdealSheafData) : Prop where
  le : I ≤ s.C
  avoids : ∀ x, X.Good gentle I x → s.C.stalk x = ⊤
  shield : ∀ x, s.C.stalk x ≠ ⊤ → (X.border x).Bare →
    Neat (P := X.place x) (I.stalk x) → s.C.stalk x = I.stalk x

end Step

/-- There is a finite run ending in the good condition everywhere. -/
inductive Run (gentle : Prop) : (X : Scene k) → X.X.IdealSheafData → Prop
  | finish {X : Scene k} {I : X.X.IdealSheafData}
      (h : ∀ x, X.Good gentle I x) : Run gentle X I
  | step {X Y : Scene k} {I : X.X.IdealSheafData}
      (s : Step X Y) (h : s.Suitable gentle I)
      (rest : Run gentle Y (s.transform I)) : Run gentle X I

section

private def start (I : X.X.IdealSheafData) : Sys X 1 :=
  fun x => ⟨⊥, I.stalk x, bot_le⟩

private lemma good (x : X.X) :
    X.Good gentle I x ↔ ¬ (start I x).Bad (X.border x) gentle := by
  have fit : Fits (X.border x) ∅ (start I x).H 0 := fits_bot
  constructor
  · rintro (e|⟨g,t,ht,h⟩)
    · exact fun bad => bad.1.proper_I e
    · exact Problem.Contact.not_bad
        ⟨t,ht,by change Meets _ _ (⊥ ⊔ _) _; rw [bot_sup_eq]; exact h⟩ fit g rfl
  · intro hn
    by_cases e : I.stalk x = ⊤
    · exact .inl e
    have hit : (start I x).Hit :=
      ((start I x).accept_one_iff).mpr (le_m e)
    have g : gentle := by_contra fun hg => hn ⟨hit, fun H => (hg H).elim⟩
    obtain ⟨t,ht,h⟩ := Problem.contact_of_not_bad fit hn
    exact .inr ⟨g,t,ht,by rw [← bot_sup_eq (van t)]; exact h⟩

private lemma start_turn (s : Step X Y) (I : X.X.IdealSheafData) (y : Y.X) :
    (start I (s.f y)).turn (s.move y) = start (s.transform I) y := by
  refine Problem.ext (s.move y).strict_bot ?_
  change (s.move y).ctrl ⊥ 1 (I.stalk (s.f y)) = (s.transform I).stalk y
  unfold Move.ctrl
  rw [s.transform_stalk, (s.move y).strict_bot, bot_sup_eq, pow_one]
  rfl

private lemma of_solved {L : Family X 1} (solve : L.Solved gentle)
    (hL : ∀ x, L.has x (start I x)) :
    Run gentle X I := by
  induction solve with
  | finish done => exact .finish (fun x => (good x).mpr (done _ _ (hL x)))
  | step s ok _ ih =>
    refine .step s ⟨?_,?_,?_⟩ (ih (fun y => ⟨_,hL _,start_turn s _ y⟩))
    · exact (le_iff_stalk ..).mpr fun x => (ok _ _ (hL x)).accept.sub
    · exact fun x g => by_contra fun ne =>
        (good x).mp g ((ok _ _ (hL x)).bad ne)
    · exact fun x ne hb hn => (ok _ _ (hL x)).shield hb ne _
        ⟨hn,bot_le,(fil_one bot_le).symm⟩

end

/-- The principalization algorithm (`gentle := False`) and
the variant used for extending horizontal borders (`gentle := True`). -/
theorem Scene.run (X : Scene k) (gentle : Prop) (I : X.X.IdealSheafData) :
    Run gentle X I := by
  let L : Family X 1 := ⟨fun x p => p = start I x⟩
  have v : L.Valid ∅ 0 := by
    refine ⟨Finset.empty_subset _, ?_, ?_, ?_⟩
    · rintro x _ rfl; exact fits_bot
    · rintro x _ _ rfl rfl; rfl
    · intro x
      exact ⟨start I, Filter.Eventually.of_forall (fun _ => rfl),
        Spread.bot, Spread.stalk I⟩
  exact of_solved (v.solved (fun _ => rfl)) (fun _ => rfl)

end OAI.NumberTheory.Transcendence.Resolution
