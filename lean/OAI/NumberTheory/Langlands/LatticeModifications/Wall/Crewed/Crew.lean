module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Job

/-!
# Lifting finitely many probes at arbitrarily high precision

The purpose is closure of a family under certain refinements, even
though lifting a probe might not persist at precisely the same
precision. Probe spaces can depend on the model, e.g. normalized
pullbacks. To ensure lifting for every refinement condition we use
simulation from any later model to an earlier model.
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

open _root_.CategoryTheory AG

variable {G : Ground}

open Job

structure Probe {X : Job G} (Y : X.Lift) where
  space : Space G.k
  src : space ⟶ Y.space
  dst : space ⟶ X.space

structure Crew (X : Job G) where
  probes : (Y : X.Lift) → ℕ → List (Probe Y)

variable {X X' : Job G} {Y : X.Lift} {Y' : X'.Lift}

namespace Probe
variable (P : Probe Y)

abbrev job : Job G := ⟨P.space, P.src ≫ Y.job.t⟩

/-- Conditions including reasonableness on the probe itself. -/
structure Fine : Prop extends P.job.Clean where
  t : P.dst ≫ X.t = P.job.t

def Lifts : Prop := ∃ h, h ≫ Y.map = P.dst

/-- Simulation over a square of base map f and model map g. -/
def To (Q : Probe Y') (f : X.space ⟶ X'.space) (g : Y.space ⟶ Y'.space) : Prop :=
  ∃ h, h ≫ Q.src = P.src ≫ g ∧ h ≫ Q.dst = P.dst ≫ f

lemma Fine.away {P : Probe Y} (h : P.Fine) : P.job.param.Away X.param P.dst :=
  Job.away_of_t _ _ _ h.t

end Probe

namespace Crew

variable (C : Crew X) (D : Crew X')

/-- Lifts permitted at higher precisions. -/
structure Aloft (Y : X.Lift) : Prop extends Y.Noble where
  lifts : ∀ᶠ r in atTop, ∀ P ∈ C.probes Y r, P.Lifts

/-- Each sufficiently precise probe over Y simulates one from Y'
(or is constant after projection), whenever there's a map of
lifts. Used for pullbacks. -/
def Sim (f : X.space ⟶ X'.space) : Prop :=
  ∀ ⦃Y'⦄, Lift.Noble Y' → ∀ᶠ r in atTop, ∀ ⦃Y⦄, Lift.Noble Y →
    ∀ ⦃g⦄, g ≫ Y'.map = Y.map ≫ f →
      ∀ᶠ s in atTop, ∀ P ∈ C.probes Y s,
        (∃ Q ∈ D.probes Y' r, P.To Q f g) ∨
          P.dst ≫ f = P.src ≫ g ≫ Y'.map

structure Ready : Prop extends X.Clean where
  fine : ∀ ⦃Y⦄, Lift.Noble Y → ∀ᶠ r in atTop, ∀ P ∈ C.probes Y r, P.Fine
  sim : C.Sim C (𝟙 _)

variable {C D}

lemma aloft_root [LiftAPI G] (C : Crew X) (x : X.Clean) : C.Aloft X.root :=
  ⟨x.root, Eventually.of_forall fun _ P _ => ⟨P.dst, rfl⟩⟩

lemma Sim.lifts {f} (s : C.Sim D f)
    (y : Y.Noble) (y' : D.Aloft Y')
    {g} (e : g ≫ Y'.map = Y.map ≫ f) :
    ∀ᶠ r in atTop, ∀ P ∈ C.probes Y r,
      ∃ h, h ≫ Y'.map = P.dst ≫ f := by
  obtain ⟨u, h, su⟩ := (y'.lifts.and (s y'.toNoble)).exists
  filter_upwards [su y e] with r sr P hp
  rcases sr P hp with ⟨Q,hQ,m,-,e⟩|c
  · obtain ⟨j, hj⟩ := h Q hQ
    exact ⟨m ≫ j, by rw [Category.assoc, hj, e]⟩
  · exact ⟨P.src ≫ g, c.symm⟩

lemma Sim.aloft {f} (s : C.Sim D f) (c : C.Ready)
    (y : Y.Noble) (y' : D.Aloft Y') {g} (p : Pulled f Y Y' g) :
    C.Aloft Y := by
  refine ⟨y, ?_⟩
  filter_upwards [s.lifts y y' p.over, c.fine y] with r h hc P hp
  obtain ⟨j,e⟩ := h P hp
  have fine := hc P hp
  exact p.lift fine.toClean P.dst j fine.away e

lemma Sim.pull [LiftAPI G] {f} (s : C.Sim D f) (c : C.Ready) (x' : X'.Clean)
    (a : X.param.Away X'.param f) (y' : D.Aloft Y') :
    ∃ Y g, C.Aloft Y ∧ Pulled f Y Y' g := by
  obtain ⟨Y, g, n, p⟩ := y'.toNoble.pull c.toClean x' a
  exact ⟨Y, g, s.aloft c n y' p, p⟩

/-- Simultaneous refinement, one model already over X and one to be pulled. -/
lemma Sim.join [LiftAPI G] {f} (s : C.Sim D f) (c : C.Ready) (x' : X'.Clean)
    (a : X.param.Away X'.param f)
    (y : C.Aloft Y) (y' : D.Aloft Y') :
    ∃ Z : Y.job.Lift, ∃ g, Z.Noble ∧ C.Aloft (Y.trans Z) ∧
      Pulled (Y.map ≫ f) Z Y' g := by
  obtain ⟨Z, g, n, p⟩ := y'.toNoble.pull y.toClean x' (Y.away.comp a)
  have m := y.toNoble.trans c.toClean n
  refine ⟨Z, g, n, ⟨m, ?_⟩, p⟩
  have hy := c.sim.lifts m y (g := Z.map) rfl
  have hy' := s.lifts m y' (g := g) p.over
  filter_upwards [hy, hy', c.fine m] with r hy hy' hc P hp
  obtain ⟨i, hi⟩ := hy P hp
  obtain ⟨j, hj⟩ := hy' P hp
  rw [Category.comp_id] at hi
  have fine := hc P hp
  have aw : P.job.param.Away Y.job.param i := by
    have h := fine.away
    rw [← hi] at h
    exact h
  obtain ⟨k, hk⟩ := p.lift fine.toClean i j aw (by rw [← Category.assoc, hi, hj])
  exact ⟨k, by
    change k ≫ Z.map ≫ Y.map = _
    rw [← Category.assoc, hk, hi]⟩

/-- Z allows lifting of a probe motion of Y: the motion has already
lifted to Y; the source after base change already lifts to Z, so we
must lift the destination. -/
def Raises (P : Probe Y) (Z : Y.job.Lift) : Prop :=
  ∀ ⦃W : Job G⦄, W.Clean →
    ∀ (m : W.space ⟶ P.space), W.param.Away P.job.param m →
    ∀ (i : W.space ⟶ Z.space), m ≫ P.src = i ≫ Z.map →
    ∀ d, d ≫ Y.map = P.dst → ∃ j, j ≫ Z.map = m ≫ d

/-- Finite control for refinement of an aloft model.
Used e.g. before choosing the tiny clipping ideal. -/
lemma Ready.control [LiftAPI G] (c : C.Ready) (y : C.Aloft Y) :
    ∀ᶠ r in atTop, ∀ ⦃Z : Y.job.Lift⦄, Z.Noble →
      (∀ P ∈ C.probes Y r, Raises P Z) → C.Aloft (Y.trans Z) := by
  filter_upwards [c.sim y.toNoble, y.lifts] with r h hr Z nz hz
  have n := y.toNoble.trans c.toClean nz
  refine ⟨n, ?_⟩
  filter_upwards [h n (g := Z.map) rfl, c.fine n] with s hs hs' Q hQ
  rcases hs Q hQ with ⟨P,hP,m,es,ed⟩|e
  · obtain ⟨d, hd⟩ := hr P hP
    have aw : Q.job.param.Away P.job.param m := by
      apply Job.away_of_t; change m ≫ P.src ≫ _ = _
      rw [← Category.assoc, es]; rfl
    obtain ⟨j, ej⟩ := hz P hP (hs' Q hQ).toClean m aw Q.src es d hd
    exact ⟨j, by
      change j ≫ Z.map ≫ Y.map = _
      rw [← Category.assoc, ej, Category.assoc, hd, ed, Category.comp_id]⟩
  · exact ⟨Q.src, e.symm⟩

end Crew
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed
