module

public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Loupe
public import OAI.NumberTheory.Langlands.LatticeModifications.Scope

/-!
# Extra badges

One plan simultaneously extending a given deck plan to *all* compatible
finite badge inventories at any examination epoch.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

open Supply
open Filter Topology
variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable {S : I → Script}

/-- Universal extension at deck. -/
def mend (q : ∀ i, Agenda (S i)) (d : Deck U) (x : ∀ i, (S i).Plan) :
    ∀ i, (S i).Plan :=
  Agenda.repair (Agenda.replace (fun i => Agenda.autoPlan (q i)) d x)

theorem mend_on (q : ∀ i, Agenda (S i)) (d : Deck U) (x : ∀ i, (S i).Plan) (i w) :
    (mend q d x i).On w :=
  Script.Plan.on_repair _ _

variable {q : ∀ i, Agenda (S i)} {d : Deck U} {x : ∀ i, (S i).Plan}

theorem mend_agree (ok : Agenda.OK q d x) :
    Agenda.Agree d (mend q d x) x :=
  (Agenda.agree_replace _ _ _).repair ok.on

theorem mend_exam (L : Loupe I)
    (hx : Agenda.Checks q L.frame d.sigils x)
    (fresh : ∀ a ∈ L.pool, Tendsto (fun i => L.zoom i a) L.f atTop)
    (works : Agenda.Works q L.frame L.pool L.zoom) :
    L.Exam q (mend q d x) := by
  have ha : Agenda.Loose q L.frame (L.letters L.pool) (fun i => Agenda.autoPlan (q i)) :=
    works.auto (.of_forall fun _ => rfl) fresh
  have hr : Agenda.Loose q L.frame (L.letters L.pool)
      (Agenda.replace (fun i => Agenda.autoPlan (q i)) d x) := by
    intro n
    filter_upwards [ha n, hx n] with i h₁ h₂ w u v
    unfold Agenda.replace
    split
    · exact h₂ _ ‹_›
    · exact h₁ _ u v

  intro A h
  exact (works.repair (.of_forall fun _ => rfl) hr).pass
    (.of_forall fun _ => Badges.withZoom_mono h)

end OAI.NumberTheory.Langlands.LatticeModifications.AssayRun
