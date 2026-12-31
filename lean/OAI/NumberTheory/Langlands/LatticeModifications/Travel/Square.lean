module

public import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Seam
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Travel

/-!
# Travel commutes across seams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Travel

open CategoryTheory Supply
open scoped Classical

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {P P' N N' C : Type*} [Canvas P] [Canvas P']
variable [Preorder P] [Preorder P'] [Category* C]
variable {R : Realm U P N} {R' : Realm V P' N'}
variable {T : Tram N C} {T' : Tram N' C}

variable {S : Seam R R'} {A : Port T T'}
variable {x y z : Stop U P N} {x' y' z' : Stop V P' N'}
variable {p : P} {p' : P'} {t : Tempo U} {t' : Tempo V}

namespace Seam

lemma Span.pal (h : S.Span x x') : S.Match x.pal x'.pal :=
  ⟨h.left.pal, h.right.pal, h.card.shape, h.weld⟩

lemma Span.lift (h : S.Span x x') :
    S.Lift {x.card} x.pal x.data {x'.card} x'.pal x'.data :=
  ⟨h.left, h.right, h.pal, Deck.sync_singleton h.card, h.lifts⟩

lemma Span.pair (h : S.Span x x') (k : S.Span y y')
    (lx : R.Valid) (ly : R'.Valid) (hx : R.Link x y) (hy : R'.Link x' y') :
    Deck.Sync S.f {x.card, y.card} {x'.card, y'.card} :=
  (Deck.tune_pair (lx.pair_layout hx).valid
    (ly.pair_layout hy).valid h.card k.card).reindex S.f.tendsto'

lemma Fit.has_span (v : S.Fit) (hp : S.Match p p') (hl : R.time t) (hr : R'.time t')
    (ht : Tempo.Sync S.f t t') (k : ℕ) :
    ∃ m m', S.Span ⟨p, t, k, m⟩ ⟨p', t', k, m'⟩ := by
  obtain ⟨m, hm⟩ := v.left.has_stop hp.left hl k
  exact ⟨m, v.has_lift hm hp hr ht⟩

lemma Fit.peer (v : S.Fit) (h : S.Span x x') (hp : S.Match p p') (k : ℕ) :
    ∃ m m', S.Span ⟨p, x.tempo, k, m⟩ ⟨p', x'.tempo, k, m'⟩ :=
  v.has_span hp h.left.in_time h.right.in_time h.card.tempo k

lemma Fit.hybrid (v : S.Fit) (h : S.Span x x') (l : S.Span y y')
    (le : x.tempo ≤ y.tempo) (le' : x'.tempo ≤ y'.tempo)
    (hp : S.Match p p') (k : ℕ) :
    ∃ m m', S.Span ⟨p, hybrid x.tempo y.tempo, k, m⟩
      ⟨p', hybrid x'.tempo y'.tempo, k, m'⟩ := by
  have hl := v.left.mix h.left.in_time l.left.in_time le
  have hr := v.right.mix h.right.in_time l.right.in_time le'
  exact v.has_span hp hl hr
    ⟨v.left.tempo hl, v.right.tempo hr,
      h.card.tempo.design, l.card.tempo.regime, l.card.tempo.traces⟩ k

end Seam

namespace Port.Valid

/-- A travel square across a seam. -/
structure Eqn (A : Port T T') (h : S.Span x x') (k : S.Span y y') : Prop where
  le : x.tempo ≤ y.tempo
  le' : x'.tempo ≤ y'.tempo
  sq : CommSq (T.travel R x y) (A.along h) (A.along k) (T'.travel R' x' y')

variable (v : A.Valid S)
include v

lemma link (h : S.Span x x') (k : S.Span y y')
    (l : R.Link x y) (l' : R'.Link x' y') : Eqn A h k := by
  obtain ⟨n, a⟩ := v.fit.left.has_tile l
  obtain ⟨n', b, hl⟩ := v.fit.tile h k a l'
  have lift : S.Lift {x.card, y.card} y.pal n {x'.card, y'.card} y'.pal n' :=
    ⟨a.station, b.station, k.pal, h.pair k v.fit.left v.fit.right l l', hl⟩
  have pl := v.fit.left.pair_active l
  have pl' := v.fit.right.pair_active l'
  have tl := v.fit.left.tgt_active l
  have tl' := v.fit.right.tgt_active l'
  exact ⟨l.step.1, l'.step.1, v.left.travel_sq v.right a b
    (A.across h.card.shape ..) (A.across h.card.shape ..)
    (v.incl h.lift lift h.pal a.inc₁ b.inc₁ h.left.active h.right.active pl pl')
    (v.incl k.lift lift h.pal a.inc₂ b.inc₂ tl tl' pl pl')
    (v.enter k.lift h.pal k.pal tl tl' k.left.active k.right.active l.pal l'.pal)⟩

variable {h : S.Span x x'} {k : S.Span y y'} {r : S.Span z z'}

lemma trans (e : Eqn A h k) (f : Eqn A k r) : Eqn A h r :=
  ⟨e.le.trans f.le, e.le'.trans f.le', v.left.travel_sq_comp v.right
    h.left k.left r.left e.le f.le h.right k.right r.right e.le' f.le' e.sq f.sq⟩

lemma symm (t : x.tempo = y.tempo) (t' : x'.tempo = y'.tempo) (e : Eqn A h k) :
    Eqn A k h :=
  ⟨t.ge, t'.ge, v.left.travel_sq_rev v.right h.left k.left t h.right k.right t' e.sq⟩

variable (h k)

lemma le (l : x.tempo ≤ y.tempo) (l' : x'.tempo ≤ y'.tempo)
    (m : x.pal ≤ y.pal) (m' : x'.pal ≤ y'.pal) : Eqn A h k := by
  obtain ⟨i, hx, hy⟩ : ∃ i, x.name ≠ i ∧ i ≠ y.name := ⟨x.name + y.name + 1, by omega⟩
  have hx' : x'.name ≠ i := (show x.name = x'.name from h.card.name) ▸ hx
  have hy' : i ≠ y'.name := (show y.name = y'.name from k.card.name) ▸ hy
  obtain ⟨_, _, g⟩ := v.fit.hybrid h k l l' k.pal i
  have xsep := h.card.tempo.left.separated
  have xsep' := h.card.tempo.right.separated
  have ysep := k.card.tempo.left.separated
  have ysep' := k.card.tempo.right.separated
  exact v.trans (v.link h g
    ⟨h.left, g.left, ⟨⟨le_rfl, l.2⟩, xsep⟩, m, hx⟩
    ⟨h.right, g.right, ⟨⟨le_rfl, l'.2⟩, xsep'⟩, m', hx'⟩)
    (v.link g k
      ⟨g.left, k.left, ⟨⟨l.1, le_rfl⟩, ysep⟩, le_rfl, hy⟩
      ⟨g.right, k.right, ⟨⟨l'.1, le_rfl⟩, ysep'⟩, le_rfl, hy'⟩)

lemma mixer (l : x.tempo ≤ y.tempo) (l' : x'.tempo ≤ y'.tempo)
    (p : P) (p' : P') (hp : S.Match p p')
    (hx : x.pal ≤ p) (hx' : x'.pal ≤ p') (hy : y.pal ≤ p) (hy' : y'.pal ≤ p') :
    Eqn A h k := by
  obtain ⟨_, _, g⟩ := v.fit.peer k hp 0
  exact v.trans (v.le h g l l' hx hx')
    (v.symm (k := g) (h := k) rfl rfl (v.le k g le_rfl le_rfl hy hy'))

/-- Prism lemma. Once two stops are lifted compatibly and in tempo order,
their travel arrows are intertwined. -/
theorem square (l : x.tempo ≤ y.tempo) (l' : x'.tempo ≤ y'.tempo) :
    CommSq (T.travel R x y) (A.along h) (A.along k) (T'.travel R' x' y') := by
  obtain ⟨_, _, _, _, _, _, ha, hb, hc, b₁, b₂, b₃, b₄, c₁, c₂, c₃, c₄⟩ :=
    v.fit.connected h.pal k.pal
  obtain ⟨_, _, g⟩ := v.fit.peer k ha 0
  exact (v.trans (v.mixer h g l l' _ _ hb b₁ b₂ b₃ b₄)
    (v.mixer g k le_rfl le_rfl _ _ hc c₃ c₄ c₁ c₂)).sq

end Port.Valid

end OAI.NumberTheory.Langlands.LatticeModifications.Travel
