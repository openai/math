module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
import all OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel

/-!
# LevelPostAPI from phase projection
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

open ArithmeticIntersections


open Tower TimeGroup

def PassPhase : Prop :=
  ∀ {B : Base} [B.Valid] {G J : Type} [Group G] [Group J]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    [TopologicalSpace J] [MeasurableSpace J] [BorelSpace J] [IsCompactLie J]
    {r} {t : Tape B.P r} {l : t.Label G} {m : PrimeMotion B.P G},
    l.Phase m → ∀ f : G →ₜ* J, Function.Surjective f → t.Full → (l.post f).Phase (m.map f)

variable (u : PassPhase) {B : Base} [B.Valid] {T : Tower B}

include u in
theorem PassPhase.compatible {q q' : LieQuotient T.K} {r} {t : Tape B.P r}
    {l : t.Label q.G} (ht : t.Full) (s : Level.Compatible q l) (h : q' ≤ q) :
    Level.Compatible q' (l.post (LieQuotient.projOfLE h)) := by
  obtain ⟨m,i,p,j⟩ := s
  let f := LieQuotient.projOfLE h
  have a := LieQuotient.projOfLE_surjective h
  have b := u j f a ht
  refine ⟨m.map f, ⟨i.retained_mem, fun _ => b.motion.continuous,
    b.motion.measurable, b.horizon, ?_⟩, ?_, b⟩
  · obtain ⟨_,_,t,h⟩ := i.hasWitness
    exact ⟨_,_,t,u h f a t⟩
  · have k : m.Transition (m.map f) (map f) :=
      ⟨TimePreserving.map _, Filter.Eventually.of_forall fun _ _ => rfl⟩
    have e : map q'.proj = (map f).comp (map q.proj) := by
      ext z
      · rfl
      · exact (LieQuotient.projOfLE_proj h _).symm
    exact e.symm ▸ p.trans k

include u in
theorem PassPhase.levelPostAPI : LevelPostAPI where
  post {B} _ {T} _ _ {r} {t} {L M} _ hl h := by
    cases M with
    | full =>
      cases L with
      | full => exact hl
      | lie q => exact hl.lie q
    | lie q =>
      cases L with
      | full => exact False.elim h
      | lie q' =>
        exact (Level.isTape_lie _).mpr ⟨hl.full, u.compatible hl.full hl.compatible h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
