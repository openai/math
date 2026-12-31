module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clone
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Twirl
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Threads
public import OAI.NumberTheory.Langlands.DG.Graph.Ride

/-!
# Storage changes preserve carriage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac
open DG Bench

variable {I : Type} {M : Machine I}
    {ν : ∀ i, (M.bench i).S.Move} {x y : Grain M.N}

lemma Shoot.twirl_spectate (f : Shoot M x y) (X) :
    (f.spectate X).twirl ν = (f.twirl ν).spectate X := by
  apply funext; intro i
  simp only [Shoot.twirl, Shoot.spectate, Shoot.val, Car.whiskR, Car.whiskL, Car.arr, Car.mk]
  erw [Stored.move_seq, Stored.move_seq, Stored.move_seq, Stored.move_passive,
    Stored.move_passive, Stored.move_wl, Stored.move_passive]
  rfl

lemma Shoot.fix_wire {f : ∀ i, (M.bench i).Arr (x.aux i) (y.aux i)}
    (h : ∀ i, (M.bench i).s.move (ν i) (f i) = f i)
    (e : x.w = y.w) : (Shoot.fromWire M x y e f).twirl ν = .fromWire M x y e f := by
  apply funext; intro i
  have aux {g : Grade} (p : 0 = g) :
      (M.bench i).s.move (ν i)
        ((Car.pure (M.R i) (M.bench i).A (f i)).regrade p).arr =
        ((Car.pure (M.R i) (M.bench i).A (f i)).regrade p).arr := by
    subst g
    change (M.bench i).s.move (ν i) (f i ≫ₐ (M.bench i).F.map _) =
      f i ≫ₐ (M.bench i).F.map _
    rw [Stored.move_seq, Stored.move_passive, h]
  exact aux _

namespace Hedge

variable {D : Type} [AddCommGroup D] {eff : D → Prop}

private lemma horiz_eq {G : Hedge M} {x y : G.grove.V}
    (d : D) {f g : G.grove.edge x y} (e : f.shoot = g.shoot) :
    (@Graph.BoxEdge.horizontal G.grove.graph (relief eff) x y f d : (G.grove.seeds eff).edge (x,d) (y,d)) =
      @Graph.BoxEdge.horizontal G.grove.graph (relief eff) x y g d := by
  have : f = g := by cases f; cases g; cases e; rfl
  subst g; rfl

/-- Change only the stationary field, to arrange a pair sharing that field. -/
abbrev moor (H : Hedge M) (s : Station I) : Hedge M := { H with st := s }

namespace Twirls

variable {G H : Hedge M}
    (t : G.Twirls (H.moor G.st) ν)
    (p : G.Open) (q : (H.moor G.st).Open)

lemma edge {x y} (g : (G.grove.seeds eff).edge x y) (a) :
    (t.seeds eff).map ((p.carriage eff).edge g a) =
      (q.carriage eff).edge ((t.seeds eff).map g) a := by
  cases g with
  | vertical => rfl
  | horizontal f d =>
    apply horiz_eq
    exact f.shoot.twirl_spectate _

lemma push (x) {a b} (f : Mor a b) :
    (t.seeds eff).map ((p.carriage eff).push x f) =
      (q.carriage eff).push ((t.seeds eff).obj x) f := by
  apply horiz_eq
  refine Shoot.fix_wire ?_ (by rfl)
  intro i
  erw [Stored.move_wl, Thread.wire, Stored.move_passive]

lemma rides {C : Ac.{0}} {s : ActionA C G.thread}
    {v : ((H.moor G.st).grove.seeds eff).Trace C}
    (h : (q.carriage eff).Rides v s) :
    (p.carriage eff).Rides
      ⟨fun x => v.obj ((t.seeds eff).obj x), fun e => v.say ((t.seeds eff).map e)⟩ s := by
  obtain ⟨i, m, n⟩ := h
  refine ⟨fun x => i ((t.seeds eff).obj x), ?_, ?_⟩
  · intro x y e a
    dsimp only
    rw [t.edge p q]
    exact m _ _
  · intro x a b f
    dsimp only
    rw [t.push p q]
    exact n _ _

end Twirls

private lemma clone {x y} (f : Shoot M x y) :
    (f.clone M.R : Shoot M x y) = f := by
  apply funext; intro i
  unfold Shoot.clone Car.clone
  rw [dite_eq_left rfl]
  rfl

variable {G H : Hedge M}

/-- As for twirls, stationary includes preserve the carriage. -/
lemma Includes.rides (t : G.Includes (R := M.R) (H.moor G.st))
    (p : G.Open) (q : (H.moor G.st).Open)
    {C : Ac.{0}} {s : ActionA C G.thread} {v : ((H.moor G.st).grove.seeds eff).Trace C}
    (h : (q.carriage eff).Rides v s) :
    (p.carriage eff).Rides
      ⟨fun x => v.obj ((t.seeds eff).obj x), fun e => v.say ((t.seeds eff).map e)⟩ s := by
  obtain ⟨i, m, n⟩ := h
  refine ⟨fun x => i ((t.seeds eff).obj x), ?_, ?_⟩
  · intro x y e a
    dsimp only
    have k : (t.seeds eff).map ((p.carriage eff).edge e a) =
        (q.carriage eff).edge ((t.seeds eff).map e) a := by
      cases e with
      | vertical => rfl
      | horizontal f d =>
        apply horiz_eq
        exact (clone _).trans (congrArg (fun f => Shoot.spectate f _) (clone f.shoot).symm)
    rw [k]
    exact m _ _
  · intro x a b f
    dsimp only
    have k : (t.seeds eff).map ((p.carriage eff).push x f) =
        (q.carriage eff).push ((t.seeds eff).obj x) f := by
      apply horiz_eq
      exact clone _
    rw [k]
    exact n _ _

end Hedge

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
