module

public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Defs

/-!
# Forcing tree for stage portal points

We will need an exact points functor on object families with the
added feature that *almost* containments of cut families (gaps
of score zero) become precise containments. We make it via forcing
on a tree of test domains and an elementary density filter.

A test domain is itself an object family. A point of X will locally
be an arrow from the test domain to X. Successive extensions of a
tree node refine the test domain along an almost epic arrow (an arrow
of conull range).
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.StagePortal
open Stage Stage.Obj

variable {I : Type} {s : ScoreScale I} {C : I → Stage}

/-- Parameters including a small skeleton. -/
structure Forest (s : ScoreScale I) (C : I → Stage) where
  M : ∀ i, (C i).Motion
  J : Type 1
  S : J → ObFam C
  cover (X : ObFam C) : ∃ j, Nonempty (∀ i, S j i ≅ₒ X i)

namespace Forest

theorem exists_of_bounded (s : ScoreScale I) [∀ i, (C i).Bounded]
    (M : ∀ i, (C i).Motion) : ∃ F : Forest s C, F.M = M := by
  choose J Y h using fun i => Bounded.skeleton (C := C i)
  refine ⟨⟨M, ∀ i, J i, fun j i => Y i (j i), ?_⟩, rfl⟩
  intro X
  choose j hj using fun i => h i (X i)
  exact ⟨j, ⟨fun i => (hj i).some.symm⟩⟩

variable (F : Forest s C)

structure Edge (j k : F.J) where
  f : (F.S k).Arrow (F.S j)
  epic : s.Reads (fun i => gap ⊤ (f i).range) 0

inductive Path : F.J → Type 1
  | root (j) : Path j
  | step {j k} (p : Path j) (e : F.Edge j k) : Path k

structure Node where
  j : F.J
  p : F.Path j

namespace Node

variable {F}

def child (a : F.Node) {k} (e : F.Edge a.j k) : F.Node := ⟨_, a.p.step e⟩

def Next (a b : F.Node) : Prop :=
  ∃ k, ∃ e : F.Edge a.j k, b = a.child e

instance : Preorder F.Node where
  le := Relation.ReflTransGen Next
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

theorem le_child (a : F.Node) {k} (e : F.Edge a.j k) : a ≤ a.child e :=
  Relation.ReflTransGen.single ⟨_, e, rfl⟩

theorem induction {a : F.Node} {P : F.Node → Prop}
    (ha : P a)
    (step : ∀ b ≥ a, P b → ∀ k (e : F.Edge b.j k), P (b.child e)) :
    ∀ b ≥ a, P b := by
  intro b h
  change Relation.ReflTransGen Next a b at h
  induction h with
  | refl => exact ha
  | tail h g ih =>
    obtain ⟨k,e,rfl⟩ := g
    exact step _ h ih k e

end Node

def filter : Filter F.Node where
  sets := {u | ∀ a, ∃ b ≥ a, ∀ c ≥ b, c ∈ u}
  univ_sets _ := ⟨_, le_rfl, fun _ _ => trivial⟩
  sets_of_superset h h' a :=
    let ⟨b,hb,j⟩ := h a
    ⟨b, hb, fun c hc => h' (j c hc)⟩
  inter_sets h h' a :=
    let ⟨b,hb,j⟩ := h a
    let ⟨d,hd,j'⟩ := h' b
    ⟨d, hb.trans hd, fun c hc => ⟨j c (hd.trans hc), j' c hc⟩⟩

theorem eventually {p : F.Node → Prop} :
    (∀ᶠ a in F.filter, p a) ↔ ∀ a, ∃ b ≥ a, ∀ c ≥ b, p c := Iff.rfl

/-- Raw data at a node. -/
abbrev DataAt (X : ObFam C) (a : F.Node) := ∀ i, F.S a.j i → X i

/-- Compatibility at a node (all immediate extensions pull back). -/
def Compat {X : ObFam C} (x : ∀ a, F.DataAt X a) (a : F.Node) : Prop :=
  ∀ (k) (e : F.Edge a.j k) i v, x (a.child e) i v = x a i (e.f i v)

abbrev restrictData {X : ObFam C} {a : F.Node} (v : F.DataAt X a)
    {k} (e : F.Edge a.j k) : F.DataAt X (a.child e) := fun i w => v i (e.f i w)

theorem section_rec (D : F.Node → Type 1)
    (base : ∀ j, D ⟨_, .root j⟩)
    (step : ∀ (a : F.Node) (k) (e : F.Edge a.j k), D a → D (a.child e)) :
    ∃ x : ∀ a, D a,
      (∀ j, x ⟨_, .root j⟩ = base j) ∧
      ∀ a k (e : F.Edge a.j k), x (a.child e) = step a k e (x a) :=
  ⟨fun a => Path.rec (motive := fun j p => D ⟨j,p⟩) base
    (fun p e => step ⟨_,p⟩ _ e) a.p, fun _ => rfl, fun _ _ _ => rfl⟩

/-- If a condition on sections can locally be achieved, and then
persists by restriction, patch solutions into a section which is
eventually compatible and eventually solves the problem. -/
theorem patch {X : ObFam C} (P : ∀ a, F.DataAt X a → Prop)
    (exists_loc : ∀ a, ∃ b ≥ a, ∃ v, P b v)
    (persists : ∀ᶠ a in F.filter, ∀ v, P a v →
      ∀ k (e : F.Edge a.j k), P (a.child e) (F.restrictData v e)) :
    ∃ x : ∀ a, F.DataAt X a, ∀ᶠ a in F.filter, P a (x a) ∧ F.Compat x a := by
  classical
  let fixAt (a) (v) :=
    if P a v then v else if h : ∃ v, P a v then h.choose else v
  have spec a v (h : ∃ v, P a v) : P a (fixAt a v) := by
    dsimp only [fixAt]
    rw [dite_eq_left h]; split
    · assumption
    · exact h.choose_spec
  obtain ⟨x,xroot,xstep⟩ := F.section_rec (F.DataAt X) (fun _ => fixAt _ 0)
    (fun _ _ e v => fixAt _ (F.restrictData v e))
  have xp a (h : ∃ v, P a v) : P a (x a) := by
    rcases a with ⟨j,p⟩
    cases p with
    | root => rw [xroot]; exact spec _ _ h
    | step p e =>
      change P _ (x ((Node.mk _ p).child e))
      rw [xstep]; exact spec _ _ h
  refine ⟨x, F.eventually.mpr fun a => ?_⟩
  obtain ⟨a',haa,H⟩ := F.eventually.mp persists a
  obtain ⟨b,hb,v,hv⟩ := exists_loc a'
  have pk : ∀ c ≥ b, P c (x c) := by
    refine Node.induction (xp b ⟨v,hv⟩) fun c hc ih k e => ?_
    exact xp _ ⟨_, H _ (hb.trans hc) _ ih k e⟩
  refine ⟨b, haa.trans hb, fun c hc => ⟨pk c hc, fun k e i w => ?_⟩⟩
  rw [xstep]
  dsimp only [fixAt]
  rw [ite_eq_left (H c (hb.trans hc) _ (pk c hc) k e)]

end Forest
end OAI.NumberTheory.ShaFiniteness.StagePortal
