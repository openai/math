module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Crew
public import OAI.NumberTheory.Langlands.AG.RowsAPI

/-!
# Links on a model
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

open _root_.CategoryTheory AG

variable {G : Ground}

open Job Space

/-- A correspondence, potentially calibrated over the two
projections. -/
structure Link (X : Job G) where
  space : Space G.k
  src : space ⟶ X.space
  dst : space ⟶ X.space

namespace Link

variable {X : Job G} (L : Link X)

abbrev job : Job G := ⟨L.space, L.src ≫ X.t⟩

lemma away : L.job.param.Away X.param L.src := fun _ _ => id

structure Fine : Prop extends L.job.Clean where
  t : L.dst ≫ X.t = L.job.t

/-- Source takes special components to special components dominantly. -/
def Tended : Prop :=
  ∀ ⦃p⦄, L.job.param.RootPoint p → X.param.RootPoint (ptMap L.src p)

/-- No other component through the destination, as is the
case when the two image points are related by a special action
preserving components. -/
structure Joint : Prop extends L.Fine where
  tended : L.Tended
  through : ∀ ⦃p⦄, L.job.param.RootPoint p → ∀ ⦃ξ⦄, X.param.RootPoint ξ →
    (ξ ≤ ptMap L.dst p ↔ ξ = ptMap L.src p)

variable {L} in
lemma Fine.away (f : L.Fine) : L.job.param.Away X.param L.dst :=
  Job.away_of_t _ _ _ f.t


/-- Given a lifted source (after base change), the destination lifts. -/
def Raises (Z : X.Lift) : Prop :=
  ∀ ⦃W : Job G⦄, W.Clean →
    ∀ (m : W.space ⟶ L.space), W.param.Away L.job.param m →
    ∀ (i : W.space ⟶ Z.space), m ≫ L.src = i ≫ Z.map →
    ∃ j, j ≫ Z.map = m ≫ L.dst

end Link

namespace Probe

variable {X : Job G} {Y : X.Lift} {P : Probe Y}

abbrev link (P : Probe Y) (d : P.space ⟶ Y.space) : Link Y.job :=
  ⟨P.space, P.src, d⟩

lemma Fine.link (f : P.Fine) {d} (e : d ≫ Y.map = P.dst) : (P.link d).Fine := by
  refine ⟨f.toClean, ?_⟩
  change d ≫ Y.map ≫ X.t = _
  rw [← Category.assoc, e]
  exact f.t

lemma raises [LiftAPI G] {Z : Y.job.Lift} (f : P.Fine)
    (x : X.Clean) (y : Y.Noble)
    {d} (e : d ≫ Y.map = P.dst) (r : (P.link d).Raises Z) :
    Crew.Raises P Z := by
  intro W w m a i h d' e'
  have := y.unique x f.toClean f.away e e'
  subst d'
  exact r w m a i h

end Probe

/-- A class of permitted lifts is closed under further lifting as
long as finitely many links are respected. -/
def Control {X : Job G} (test : Link X → Prop) (ok : X.Lift → Prop) : Prop :=
  ∃ s : Set (Link X), s.Finite ∧ (∀ L ∈ s, test L) ∧
    ∀ ⦃Z⦄, Lift.Noble Z → (∀ L ∈ s, L.Raises Z) → ok Z

lemma Control.mono {X : Job G} {test test' ok ok'} (c : Control test ok)
    (t : ∀ L : Link X, test L → test' L)
    (h : ∀ ⦃Z⦄, Lift.Noble Z → ok Z → ok' Z) :
    Control test' ok' := by
  obtain ⟨s, hs, ht, hc⟩ := c
  exact ⟨s, hs, fun _ hl => t _ (ht _ hl), fun _ n k => h n (hc n k)⟩

lemma Crew.Ready.controls [LiftAPI G] {X : Job G} {C : Crew X} {Y : X.Lift}
    (c : C.Ready) (y : C.Aloft Y) {test : Link Y.job → Prop}
    (t : ∀ᶠ r in atTop, ∀ P ∈ C.probes Y r, ∀ d, d ≫ Y.map = P.dst →
      (P.link d).Fine → test (P.link d)) :
    Control test (fun Z => C.Aloft (Y.trans Z)) := by
  obtain ⟨r, ctrl, fine, lift, t⟩ :=
    ((c.control y).and <| (c.fine y.toNoble).and <| y.lifts.and t).exists
  let I := {P // P ∈ C.probes Y r}
  have : Finite I := (C.probes Y r).finite_toSet
  choose d hd using show ∀ p : I, ∃ d, d ≫ Y.map = p.val.dst from fun p => lift _ p.2
  let links (i : I) := i.1.link (d i)
  refine ⟨Set.range links, Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact t _ i.2 _ (hd i) ((fine _ i.2).link (hd i))
  intro Z n r
  refine ctrl n fun P h => ?_
  exact Probe.raises (fine _ h) c.toClean y.toNoble (hd ⟨P,h⟩) (r _ ⟨⟨P,h⟩,rfl⟩)

class LinkAPI (G : Ground) : Prop where
  agree {X : Job G} {L : Link X} (j : L.Joint) (x : X.Clean) (D : VDiv X.param) :
    VDiv.barePull L.away D = VDiv.barePull j.toFine.away D

alias Link.Joint.agree := LinkAPI.agree

lemma Link.Joint.agreeR [LinkAPI G] {X : Job G} {L : Link X}
    (j : L.Joint) (x : X.Clean) (D : VDivR X.param) :
    VDivR.barePull L.away D = VDivR.barePull j.toFine.away D := by
  induction D using RealCoeff.inductionOn
  case add a b h i => simp only [map_add, h, i]
  case smul r D h => simp only [map_smul, h]
  case of' d => simp only [VDivR.barePull_of, j.agree x]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed
