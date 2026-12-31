module

public import OAI.NumberTheory.Langlands.ModelLane

/-!
# Reading larger-system cuts on subsystem intervals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac


universe u

variable {C : Ac.{u}} [Tensor C] {R S : WireSys C} {X : C}

/-- A categorical lift of a wire embedding (e.g., subsystem inclusion).
This is a convenient bundle to discuss cuts of the larger system on an interval
of the smaller one. -/
structure Screen (e : R.Emb S) where
  base : R.Model
  ambient : S.Model
  square : WireSquare base.wire ambient.wire
  eqn : square.cut.comp base.cut = ambient.cut.comp e

namespace Screen

variable {e : R.Emb S} (N : Screen e) {A : N.base.cat}

theorem exists_of_models [HasWireExtensions.{u}] (M : R.Model) (L : S.Model)
    (e : R.Emb S) : ∃ N : Screen e, N.base = M ∧ N.ambient = L := by
  obtain ⟨s,h⟩ := M.liftModel L e
  exact ⟨⟨M,L,s,h⟩,rfl,rfl⟩

/-- Base cuts on base intervals. -/
abbrev ground := ofCategory N.base.cat

/-- Larger cuts on base intervals. -/
abbrev fieldSys := N.square.emb.wireSys

/-- Larger cuts on wire intervals are exactly the original system. -/
def beam : S.EmbOver N.base.wire N.fieldSys :=
  (N.square.lane.toEmb.comp N.ambient.cut).asOver

theorem beam_surjective (p : N.fieldSys.pred (N.base.wire X)) : ∃ x, N.beam x = p := by
  obtain ⟨y,rfl⟩ := N.square.lane_surjective p
  obtain ⟨x,rfl⟩ := N.ambient.surjective y
  exact ⟨x,rfl⟩

/-- Map base cuts to larger. -/
def rise : N.ground.Emb N.fieldSys :=
  N.square.roof.cut.comp (Emb.id _).embOverId.toEmb

theorem beam_app (p : R.pred X) : N.beam (e p) = N.rise (N.base.cut p) := by
  change N.square.lane ((N.ambient.cut.comp e) p) = _
  rw [← N.eqn]
  exact N.square.lane_cut _

/-- Lift cut to wire via a presentation: injective `i` identifies an
upper endpoint, `q` is the interval quotient. -/
def lift {B : N.base.cat} (i : Mor B (N.base.wire X)) (q : Mor B A)
    (p : N.fieldSys.pred A) : S.pred X :=
  (N.beam_surjective (N.fieldSys.map i (N.fieldSys.pre q p))).choose

theorem beam_lift {B : N.base.cat} (i : Mor B (N.base.wire X)) (q : Mor B A)
    (p : N.fieldSys.pred A) :
    N.beam (N.lift i q p) = N.fieldSys.map i (N.fieldSys.pre q p) :=
  (N.beam_surjective _).choose_spec

/-- Cut belongs to intermediate system (probed using all presentations;
for invariant subsystems one suffices). -/
def LiesIn (V : S.Sub) (p : N.fieldSys.pred A) : Prop :=
  ∀ {X B} (i : Mor B (N.base.wire X)) (q : Mor B A), i.Monic → q.Epic →
    V.mem (N.lift i q p)

end Screen
end OAI.NumberTheory.Langlands.WireSys
