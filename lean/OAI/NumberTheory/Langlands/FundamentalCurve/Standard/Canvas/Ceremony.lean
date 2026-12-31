module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.DialLab

/-!
# Seeding with relative phase projectors

We make flags (see DialLab). Include pair projectors as seeds; work in
the wider model so unary phase projectors can aid the commutation argument
even if they're not available in the stage's model.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open Shadow
open scoped Classical

variable {k : Type} [Field k] {C : Canvas k}

namespace Preset

variable {i : C.pool.I} (P : C.Preset i) (h : C.Solid) {S : Cof}

theorem front (a : Kept C.E S.val) (r : a.val.Rep)
    {x} (m : x ∈ P.controls) (hard : C.Hard S x) :
    P.Front h.room a.val r (h.room.face a.val r x) :=
  ⟨_, m, h.room.spec a r hard⟩

/-- A scalar hard control reads out as a singleton seed at every pose of this stage.
Thus after placement it is written in the unary word. -/
theorem gate {p : C.pool.Move} (color : C.X.palette.color (p i) = P.token h.room)
    {x} (m : x ∈ P.controls) (ok : C.X.OK S.val x) :
    C.Writes S {p i} (C.d.move p x) := by
  obtain ⟨f, t⟩ := h.toGood.tracks ok (P.word m)
  rw [← t.origin]
  change C.Writes S _ (C.X.origin S.val (moveFamily _ p f))
  have bg := (C.surface S).move p t.bg
  rw [Finset.map_singleton] at bg
  refine C.writes ((C.X.bg ..).mp bg) ?_
  intro a
  have seed : P.Seed h.room a.val {i} (f a) := by
    refine ⟨by simp, (C.surface S).valid t.bg a, ?_⟩
    intro r q _ _ _ _ c
    rw [← h.room.tracks a r t]
    exact c _ (P.front h a r m (h.hard ok))
  apply Stage.accept_of_seed
  change (C.X.palette.color (p i)).seed (p i) a.val {p i} _
  rw [color]
  have k := P.seed h.room seed p
  rwa [Finset.map_singleton] at k

variable {L : C.Lab} {u : C.Dial} (stock : L.Stock i u)

/-- Re-place a spectator. -/
private theorem replace {i j : C.pool.I} (ne : i ≠ j)
    (p : C.pool.Move) (t : Finset C.pool.I) :
    ∃ q : C.pool.Move, p i = q i ∧ q j ∉ t := by
  obtain ⟨x, w, n⟩ := C.pool.fresh_finset (insert (p i) t) (C.pool.wire (p j))
  obtain ⟨e, eqn, fixes⟩ := Place.exists_swap w.symm
  subst x
  simp at n
  exact ⟨e.val * p, (fixes _ (p.injective.ne ne) (Ne.symm n.1)).symm, n.2⟩

variable {j : C.pool.I} {v w : C.Dial}

/-- Commutation by disjointness with a spectator. -/
private theorem disjoint
    (v' : L.toEvents.Unary S j v) {d} (reg : L.reg S d)
    (a : Kept C.E S.val) (r : a.val.Rep)
    {t y} (m : y ∈ (h.room.model a.val).onWord t)
    (p : C.pool.Move) (fresh : p j ∉ t) :
    Commute ((h.room.model a.val).move p (h.room.face a.val r (v d))) y := by
  have one := (h.room.model a.val).move_mem p (h.room.word a r (v'.hard reg) (v'.mem reg))
  exact (h.room.model a.val).commute one m (by simpa using fresh)

include stock

/-- Every scalar relative phase projector with a stock spectator
gives a seed, provided all unary phase controls for this stage are
included. This allows e.g. a single preset across stages. -/
theorem phase
    (cover : L.toEvents.cells S u ⊆ P.controls)
    (vj : L.Stock j v) (ne : i ≠ j) (pair : L.toEvents.Pair S i j u v w)
    {d} (reg : L.reg S d) {f} (t : C.X.Tracks S.val {i,j} (w d) f)
    (a : Kept C.E S.val) :
    P.Seed h.room a.val {i,j} (f a) := by
  refine ⟨by simp, (C.surface S).valid t.bg a, ?_⟩
  intro r p s y m meet c
  rw [← h.room.tracks a r t]
  refine h.room.centralize a r (h.hard t.ok) p (pair.forward reg) ?_
  rintro _ (⟨_, e, rfl⟩ | ⟨_, e, rfl⟩)
  · have hard := (L.unary stock S).hard e
    exact ⟨hard, c _ (P.front h a r (cover ⟨_, e, rfl⟩) hard)⟩
  · have fresh : p j ∉ s := fun b =>
      ne.symm (p.injective (meet _ (Finset.mem_map.mpr ⟨_, by simp, rfl⟩) b))
    exact ⟨(L.unary vj S).hard e, disjoint h (L.unary vj S) e a r m p fresh⟩

/-- The pair seeds suffice for detection of unary phase projectors. -/
theorem detects_of_pair (vj : L.Stock j v) (ne : i ≠ j)
    (pair : L.toEvents.Pair S i j u v w)
    (a : Kept C.E S.val) (tkn : Token C.X.scope.model)
    (seed : ∀ {d}, L.reg S d → ∀ {f}, C.X.Tracks S.val {i,j} (w d) f →
      tkn.seed i a.val {i,j} (f a))
    {d} (reg : L.reg S d)
    (r : a.val.Rep) :
    h.room.Detects i a.val (fun x => tkn.seed x a.val)
      (h.room.face a.val r (u d)) := by
  intro q s y m c
  obtain ⟨p, eqn, fresh⟩ := replace ne q s
  rw [eqn] at c
  have g := L.unary stock S
  rw [Model.move_congr _ (h.room.word a r (g.hard reg) (g.mem reg))
    (show ∀ i' ∈ ({i} : Finset _), q i' = p i' by simpa using eqn)]
  refine h.room.centralize a r ((L.unary stock S).hard reg) p (pair.backward reg) ?_
  rintro _ (⟨_, e, rfl⟩ | ⟨_, e, rfl⟩)
  · refine ⟨h.hard (pair.scalar e), ?_⟩
    obtain ⟨_, t⟩ := h.toGood.tracks (pair.scalar e) (pair.mem e)
    rw [h.room.tracks a r t, ← h.room.enlarge.move]
    refine (c _ _ (tkn.move p (seed e t)) ?_).map _
    intro x hx xs
    simp only [Finset.map_insert, Finset.map_singleton, Place.emb_apply,
      Finset.mem_insert, Finset.mem_singleton] at hx
    exact hx.resolve_right (fun e => fresh (e ▸ xs))
  · exact ⟨(L.unary vj S).hard e,
      disjoint h (L.unary vj S) e a r (h.room.enlarge.word _ m) p fresh⟩

/-- Use a pair with a copy for detection in our token. -/
theorem detects (cover : L.toEvents.cells S u ⊆ P.controls)
    {d} (reg : L.reg S d)
    (a : Kept C.E S.val) (r : a.val.Rep) :
    h.room.Detects i a.val (fun x => (P.token h.room).seed x a.val)
      (h.room.face a.val r (u d)) := by
  obtain ⟨k, wire, n⟩ := C.pool.fresh_finset {i} (C.pool.wire i)
  obtain ⟨q, eqn, _⟩ := Place.exists_swap wire.symm
  subst k
  have ne : i ≠ q.val i := Ne.symm (by simpa using n)
  have copy := L.advance stock 0 q.val
  obtain ⟨_, pair⟩ := L.pair stock copy ne S
  exact detects_of_pair h stock copy ne pair a _ (fun e _ t =>
    (P.seeds _).seed_token (P.phase h stock cover copy ne pair e t a)) reg r

/-- Placement gives a flag. -/
def flag {p : C.pool.Move} (color : C.X.palette.color (p i) = P.token h.room)
    (cover : L.toEvents.cells S u ⊆ P.controls) : L.Flag S S where
  i := p i
  u := C.advance u 0 p
  stock := L.advance stock 0 p
  solid := h
  detects {d} reg a r := by
    have hard := (L.unary stock S).hard reg
    change h.room.Detects (p i) a.val (fun x => (C.X.palette.color (p i)).seed x a.val)
      (h.room.face _ _ (C.advance u 0 p d))
    rw [color, advance, profile, time_zero, C.D.sc.tr_one hard.rat, h.room.move a r p hard]
    exact (P.detects h stock cover reg a r).move p

end Preset

namespace Lab

variable (L : C.Lab) {i : C.pool.I} {u : C.Dial} {S : Cof}

/-- A flag with additional gate controls, on a fresh row. -/
theorem flag_writes (h : C.Solid) (stock : L.Stock i u)
    (X : Set C.d.R)
    (ok : ∀ x ∈ X, C.X.OK S.val x)
    (mem : ∀ x ∈ X, x ∈ C.d.onWord {i})
    (joint : ∀ x ∈ X, ∀ y ∈ X, Commute x y)
    (cell : ∀ x ∈ X, ∀ d, L.reg S d → Commute x (u d))
    (Z : Set C.pool.I) (small : Cardinal.mk Z < C.pool.κ) :
    ∃ (p : C.pool.Move) (a : L.Flag S S), p i ∉ Z ∧ a.i = p i ∧
      a.u = C.advance u 0 p ∧ ∀ x ∈ X, C.Writes S {p i} (C.d.move p x) := by
  have b := L.unary stock S
  let P : C.Preset i := {
    controls := L.toEvents.cells S u ∪ X
    rat := by
      rintro _ (⟨_, e, rfl⟩ | m)
      · exact (b.hard e).rat
      · exact (h.hard (ok _ m)).rat
    word := by
      rintro _ (⟨_, e, rfl⟩ | m)
      · exact b.mem e
      · exact mem _ m
    joint := by
      rintro _ _ (⟨_, e, rfl⟩ | e) (⟨_, g, rfl⟩ | g)
      · exact b.commute e g
      · exact (cell _ g _ e).symm
      · exact cell _ e _ g
      · exact joint _ e _ g
  }
  obtain ⟨p, n, c⟩ := P.fresh h.room Z small
  exact ⟨p, P.flag h stock c Set.subset_union_left, n, rfl, rfl,
    fun x m => P.gate h c (.inr m) (ok x m)⟩

/-- A single fresh row and unary dial usable at all stages. -/
theorem flags (h : C.Solid)
    (Z : Set C.pool.I) (small : Cardinal.mk Z < C.pool.κ) :
    ∃ i u, i ∉ Z ∧ ∃ a : ∀ S, L.Flag S S, ∀ S, (a S).i = i ∧ (a S).u = u := by
  obtain ⟨i, u, stock⟩ := L.some
  let P : C.Preset i := {
    controls := {x | ∃ S, x ∈ L.toEvents.cells S u}
    rat := by
      rintro _ ⟨_, _, e, rfl⟩
      exact ((L.unary stock _).hard e).rat
    word := by
      rintro _ ⟨_, _, e, rfl⟩
      exact (L.unary stock _).mem e
    joint := by
      rintro _ _ ⟨S, _, e, rfl⟩ ⟨T, _, g, rfl⟩
      exact (L.unary stock (S.inter T)).commute
        (L.mono e Set.inter_subset_left) (L.mono g Set.inter_subset_right)
  }
  obtain ⟨p, n, c⟩ := P.fresh h.room Z small
  exact ⟨_, C.advance u 0 p, n,
    (fun S => P.flag h stock c (fun _ m => ⟨S, m⟩)), fun _ => ⟨rfl, rfl⟩⟩

theorem fresh (h : C.Solid) (S) (Z : Set C.pool.I) (small : Cardinal.mk Z < C.pool.κ) :
    ∃ a : L.Flag S S, a.i ∉ Z := by
  obtain ⟨_, _, n, a, e⟩ := L.flags h Z small
  exact ⟨a S, (e S).1.symm ▸ n⟩

end Lab
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
