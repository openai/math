module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quotes
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport
public import OAI.NumberTheory.Langlands.BUP.Bridge
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Comparing sampled reps through a split
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stack
open DG CategoryTheory Filter

variable {ι : Type} {L : Lab ι}
  {I : Type} {U : UFrame I}
  {J : I → Type} {V : ∀ i, UFrame (J i)}
  {K : Type} {W : UFrame K}
  {s : Stack U V W L} {d : ℕ}

variable {G : Graph} [BookLaw] [SplitLaw]

theorem Good.passport (g : s.Good d) :
    s.flat.book.Passport s.nested.book (.id _) 1 s.split :=
  ⟨(Route.enters_id _).toSafe,fun hz => g.quotes hz⟩

set_option backward.isDefEq.lazyProjDelta false in
theorem Good.issue (g : s.Good d)
    {z : G.Rep s.F.pre.Obj} {y : ∀ i, G.Rep (s.R i).cat.Obj}
    (f : ∀ v i (h : s.Share (z.obj v) i), (s.R i).ob (s.piece h) ⟶ (y i).obj v)
    (iso : ∀ v, ∀ᶠ i in U.f, ∀ h, IsIso (f v i h))
    (nat : ∀ {v w} (e : G.edge v w), ∀ᶠ i in U.f, ∀ h k,
      (s.R i).q.h.map (s.pieceMap (z.map e) h k) ≫ f w i k = f v i h ≫ (y i).map e) :
    s.N.Issues y ((z.post s.F.q.h).post s.split.h) := by
  have bulk : s.N.RepBulk y :=
    fun v => g.stack (x := z.obj v) ((iso v).mono fun i hi h => by
      have := hi h
      exact ⟨asIso (f v i h)⟩)
  let a v : s.Link := ⟨z.obj v,bulk.load.obj v,fun {i} => f v i,iso v⟩
  obtain ⟨c⟩ := g.computes
  refine ⟨bulk.load,bulk.iso,⟨(Graph.Rep.isoMk (fun v => c.app (a v)) ?_).symm⟩⟩
  intro v w e
  refine c.square (a := a v) (b := a w) (z.map e) (bulk.load.map e) ?_
  filter_upwards [nat e] with i hi h k
  have : s.N.speck (bulk.load.map e) i = (y i).map e :=
    s.N.eval_hom _ i
  rw [this]
  exact hi h k

/-- A sparse sample can be computed through the split followed by row issues.
The edge correspondence and vertex isomorphisms need hold only over the stack.
-/
theorem Good.splitIssues (g : s.Good d)
    {x : ∀ k, G.Rep (s.A k).C.Obj} {X : G.Rep s.F.cat.Obj}
    (a : s.F.Issues x X)
    {H : I → Graph} {f : ∀ i, G.Dap (H i)}
    (total : Graph.Dap.Total U.f f)
    {y : ∀ i (j : J i), (H i).Rep (s.A (s.r ⟨i,j⟩)).C.Obj}
    {Y : ∀ i, (H i).Rep (s.R i).cat.Obj}
    (b : ∀ᶠ i in U.f, (s.R i).Issues (y i) (Y i))
    (m : Glimmers (U.bind V).f (fun p => x (s.r p))
      (fun p => (f p.1).fill (y p.1 p.2))) :
    s.N.Issues (fun i => (f i).fill (Y i)) (X.post s.split.h) := by
  classical
  obtain ⟨z,u,⟨v⟩⟩ := a
  obtain ⟨t⟩ := (Glimmers.of_iso (fun p : (i : I) × J i => u (s.r p))).trans m
  let ok i := Nonempty ((s.R i).Bridge (f i) (y i) (Y i))
  have full : ∀ᶠ i in U.f, ok i :=
    (g.rows.and b).mono fun _ h => h.2.bridge h.1.inPrint.valid h.1.inPrint.thin _
  let plug w i (h : s.Share (z.obj w) i) : (s.R i).ob (s.piece h) ⟶ ((f i).fill (Y i)).obj w :=
    if p : ok i ∧ (f i).ok w then p.1.some.app p.2 (fun j => t.app ⟨i,j⟩ w) else 0
  refine (g.issue plug ?_ ?_).iso (fun _ => ⟨.refl _⟩) ⟨Graph.Rep.isoPost v _⟩
  · intro w
    filter_upwards [full.and (total.ok w), U.eventually_bind.mp (t.iso w)] with i p hi h
    unfold plug
    rw [dite_eq_left p]
    exact p.1.some.iso hi
  intro w r e
  filter_upwards [full.and (total.ok w), full.and (total.ok r), total.has e,
    U.eventually_bind.mp (t.nat e)] with i p q l hi h k
  unfold plug
  rw [dite_eq_left p,dite_eq_left q]
  apply p.1.some.nat _ _ l
  exact hi.mono fun _ eq => by rw [pieceMap_speck]; exact eq

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stack
