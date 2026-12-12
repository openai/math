module

public import OAI.NumberTheory.Transcendence.Geo.SA.FrameCompute
public import OAI.NumberTheory.Transcendence.Geo.SA.EffTopology
import OAI.NumberTheory.Transcendence.Geo.Betti.Admission

/-! # Effective frame of semialgebraic simplices

We work with the test family giving a basis of enumerable chains
and decidable equality of generators. It gives the same cohomology
as with the full singular complex, even including the same
representation: the test family includes exactly the representable
simplices, so that the algorithmic description of a cochain and of
its restriction are identical.
-/

@[expose] public section
noncomputable section

open CategoryTheory Simplicial

namespace OAI.NumberTheory.Transcendence.Effective.FramePerf
open Betti Frame Geo BettiEff

/-! ## Restriction principle -/

structure Restriction {F G : Frame} [CoReps F] [CoReps G] (f : F ⟶ G) : Prop where
  weak : Weak f
  surj (A : Type) [AddCommGroup A] (i) : Function.Surjective ((f.pull A).f i)
  same (A : Type) [AddCommGroup A] [ERep A] (i) (x) : getE ((f.pull A).f i x) = getE x

open Cx in
lemma lift_cycle {X Y : Cx} (f : X ⟶ₖ Y) (hf : f.Qiso)
    (hs : ∀ i, Function.Surjective (f.f i))
    {i : ℤ} {y : Y.E i} (hy : Y.Cycle y) :
    ∃ x, X.Cycle x ∧ f.f i x = y := by
  obtain ⟨a,h⟩ := (hf i).2 (Y.cl y)
  obtain ⟨x,hx,rfl⟩ := cl_surj a
  rw [f.H_cl hx, cl_eq_cl (hx.map f) hy, bdry_iff (sub_add_cancel i 1)] at h
  obtain ⟨w,e⟩ := h
  obtain ⟨z,rfl⟩ := hs _ w
  exact ⟨x - X.d (sub_add_cancel i 1) z, hx.sub (cycle_d _ _), by
    rw [map_sub, ← f.comm, e, sub_sub_cancel]⟩

lemma transfer_restriction :
    Can (ALL (F G : Frame) [CoReps F] [CoReps G]
      (f : F ⟶ G) (_ : Restriction f),
      frHData F ⟶ₑ frHData G) := by
  eff_intro' F G f h +alg
  eff_apply transfer F G f h.weak
  · eff_apply alg
  · eff_intro' A i x
    rw [h.same]
    eff
  · eff_intro' A i (b,hb)
    eff_obtain y hy := hb
    obtain ⟨x,hx,e⟩ := lift_cycle (f.pull A) (h.weak A) (h.surj A) hy.1
    eff_have : getE x
    · rw [← h.same, e]
      eff
    eff_use (G.cochain A).cl x
    · eff
    · rw [Cx.Hom.H_cl _ hx,e,hy.2]

lemma task_ext {A B : ETask} (h : ∀ r, Solves A r ↔ Solves B r) : A = B := by
  cases A
  cases B
  exact congrArg ETask.mk (funext fun r => propext (h r))

/-! ## Semialgebraic frame -/

instance repsSS (K : SSet.{0}) [∀ i, ERep (SS.Gen K i)] : CoReps (SS.frame K) :=
  ⟨fun A _ _ i => repSSCochain K A i⟩

@[scoped effect] lemma ss_data :
    Can (BSS K,
      (INPUT n i, getE (@faceGen K n i)) ⟶ₑ
      (INPUT i, enumerate (SS.Gen K i) ∧ₑ decEqE (SS.Gen K i)) ⟶ₑ
      frData (SS.frame K)) := by
  eff_intro' K +_ +h
  eff_split
  · eff_intro' A +_
    eff
  eff_split
  · eff_apply h
  · eff_use 0
    · eff
    · rintro (_|_) s
      · exact Int.natCast_nonneg _
      · exact isEmptyElim s

section
variable (X : Type) [TopologicalSpace X] [SACoord X]

abbrev saK : SSet.{0} := (SA.test ∅ X).K

def incK : saK X ⟶ sing X := (SA.test ∅ X).run

abbrev fr : Frame := SS.frame (saK X)

instance repGen [SACode X] (i : ℤ) : ERep (SS.Gen (saK X) i) :=
  .via (SS.Gen.map (incK X))

variable [SACode X]

lemma range_gen [ESATheory] (hx : Can (spaceData X))
    (i) (s : SS.Gen (sing X) i) (hs : Eff s) :
    s ∈ Set.range (SS.Gen.map (incK X)) := by
  cases i with
  | negSucc => exact isEmptyElim s
  | ofNat n =>
    let t : C(simplex n,X) := s
    have : Can (esa t) := hs
    have : SA ∅ t := by esa_sa
    exact ⟨⟨t,this⟩,rfl⟩

lemma restriction [ESATheory] [SATopology] (hx : Can (spaceData X)) :
    Restriction (SS.frameMap (incK X)) where
  weak := by
    have : SASpace ∅ X := by esa_sa
    exact fun A _ => (SA.test_good ∅ X).qiso_incl (A := A)
  surj A _ i := Test.pull_surjective (Test.incl (SA.test ∅ X)) Function.injective_id
  same A _ _ i x := task_ext fun r => by
    constructor
    · intro h s a ha
      obtain ⟨t,rfl⟩ := range_gen X hx i s ⟨_,ha⟩
      exact h t a ha
    · exact fun h t => h (SS.Gen.map (incK X) t)

end

@[scoped effect] lemma inc_gen :
    Can (BSpace X, ALL [SACoord X], ALL i, getE (SS.Gen.map (i := i) (incK X))) := by
  eff_intro' X i (s,h)
  eff_apply h

variable [ESATheory]

@[scoped effect] lemma sa_face :
    Can (BSpace X, ALL [SACoord X], INPUT n i, getE (@faceGen (saK X) n i)) := by
  eff_intro' X n i s
  eff_change getE (faceGen (sing X) i (SS.Gen.map (incK X) s))
  eff

@[scoped effect] lemma sa_dec :
    Can (ESPACE X, INPUT i, decEqE (SS.Gen (saK X) i)) := by
  eff_intro' X i s t
  have h : Function.Injective (SS.Gen.map (i := i) (incK X)) := by
    cases i with
    | ofNat n => exact (SA.test ∅ X).inj n
    | negSucc => exact fun s => isEmptyElim s
  rw [← h.eq_iff]
  eff

@[scoped effect] lemma sa_enum :
    Can (ESPACE X, INPUT i, enumerate (SS.Gen (saK X) i)) := by
  eff_intro' X i
  eff_destruct! i with [n] [n]
  · eff_enum fun t : {f : SAMap (simplex n) X // Continuous f} =>
      ⟨⟨t.val,t.property⟩,t.val.sa⟩
    · exact fun s => ⟨⟨⟨s.val,s.property⟩,s.val.continuous⟩,rfl⟩
    · esa_eff
    · eff_intro' t
      eff_change getE t
      eff
  · eff [can_listAll_empty_type]

@[scoped effect] lemma sa_data : Can (ESPACE X, frData (fr X)) := by
  eff_intro' X +_
  eff_apply ss_data <;> eff

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [SACoord X] [SACoord Y]

def mapK (f : C(X,Y)) (hf : SA ∅ f) : saK X ⟶ saK Y :=
  (SA.testHom f hf).app

def map (f : C(X,Y)) (hf : SA ∅ f) : fr X ⟶ fr Y :=
  SS.frameMap (mapK f hf)

omit [ESATheory] in
lemma map_weak [SATopology] [SASpace ∅ X] [SASpace ∅ Y]
    (f : C(X,Y)) (hf : SA ∅ f)
    (h : ∀ (A : Type) [AddCommGroup A], (pull A f).Qiso) :
    Weak (map f hf) := by
  intro A _
  change (SS.pull A (mapK f hf)).Qiso
  have e : (SS.pull A (mapK f hf)).comp (SS.pull A (incK Y)) =
        (SS.pull A (incK X)).comp (SS.pull A (singMap f)) := by
    rw [← SS.pull_comp, ← SS.pull_comp]
    rfl
  have hi : (SS.pull A (incK Y)).Qiso := (SA.test_good ∅ Y).qiso_incl
  apply hi.cancel_right
  rw [e]
  exact (SA.test_good ∅ X).qiso_incl.comp (h A)
end

@[scoped effect] lemma sa_gen_map :
    Can (BSpace X Y, ALL [SACoord X] [SACoord Y],
      INPUT f : C(X,Y), ALL hf, INPUT i, getE (SS.Gen.map (i := i) (mapK f hf))) := by
  eff_intro' X Y f hf i s
  have e : SS.Gen.map (incK Y) (SS.Gen.map (mapK f hf) s) =
      SS.Gen.map (singMap f) (SS.Gen.map (incK X) s) := by
    cases i with
    | ofNat => rfl
    | negSucc => exact isEmptyElim s
  eff_change getE (SS.Gen.map (incK Y) (SS.Gen.map (mapK f hf) s))
  rw [e]
  eff

@[scoped effect] lemma sa_map :
    Can (BSpace X Y, ALL [SACoord X] [SACoord Y],
      INPUT f : C(X,Y), ALL hf, frMap (map f hf)) := by
  eff_intro' X Y f hf A +_
  eff_change getE (SS.pull A (mapK f hf))
  eff

end OAI.NumberTheory.Transcendence.Effective.FramePerf
