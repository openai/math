module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Lift
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Border
public import Mathlib.Data.PNat.Basic

/-!
# The resolution game at a place

A problem records two ideals: ambient equations for a smooth subspace,
and a marked ideal on it (represented upstairs). Two problems are
equivalent if they have the same permissible centers and this remains
true after any sequence of permissible moves.

This local formulation means we need only elementary places and moves,
even though the equivalence ultimately serves a global glueing role.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

@[ext]
structure Problem (P : Place k) (m : ℕ+) where
  H : Ideal P.A
  I : Ideal P.A
  le : H ≤ I

variable {P Q : Place k} {m n : ℕ+}
  {B : Border P} {B' : Border Q} {c : ℕ} {F S : Finset ℕ}
  {p : Problem P m} {q : Problem P n} {s : Move P Q}
  {C : Ideal P.A}

namespace Problem

variable (p)

/-- The order condition along a center. -/
structure Accept (C : Ideal P.A) : Prop where
  le : p.H ≤ C
  order : p.I ≤ fil p.H C m

/-- We are on the cosupport. -/
abbrev Hit := p.Accept P.m

def turn (s : Move P Q) : Problem Q m where
  H := s.strict p.H
  I := s.ctrl p.H m p.I
  le := s.le_ctrl

lemma accepts_top : p.Accept ⊤ := ⟨le_top, by rw [fil_top_right]; exact le_top⟩


lemma accept_one_iff (p : Problem P 1) : p.Accept C ↔ p.I ≤ C := by
  constructor
  · intro a; exact a.order.trans (fil_one a.le).le
  · intro h
    have e := p.le.trans h
    exact ⟨e, h.trans (fil_one e).ge⟩

variable {p}

lemma Accept.mono (a : p.Accept C) {K : Ideal P.A} (le : C ≤ K) : p.Accept K :=
  ⟨a.le.trans le, a.order.trans (fil_mono le_rfl le)⟩

lemma Accept.sub (a : p.Accept C) : p.I ≤ C := a.order.trans (fil_le a.le m.pos)

lemma Accept.flag (a : p.Accept C) (h : Neat p.H) (hc : Neat C) : Flag p.H C :=
  ⟨h, hc, a.le⟩

lemma Accept.hit (a : p.Accept C) (ne : C ≠ ⊤) : p.Hit :=
  a.mono (le_m ne)

lemma Hit.proper (a : p.Hit) : p.H ≠ ⊤ := le_m_iff.mp a.le
lemma Hit.proper_I (a : p.Hit) : p.I ≠ ⊤ := le_m_iff.mp a.sub

lemma neat_turn (h : Neat p.H) (a : p.Accept s.C) : Neat (p.turn s).H :=
  s.neat_strict h a.le

lemma fit_turn (h : Fits B F p.H c) (x : Cross B B' s S) (a : p.Accept s.C) :
    Fits B' F (p.turn s).H c :=
  x.fits h a.le

lemma hit_of_turn (h : Neat p.H) (a : p.Accept s.C) (b : (p.turn s).Hit) : p.Hit :=
  ⟨le_m (s.proper_of_strict b.proper),
    s.order_le h a.le a.order b.proper (Nat.le_succ _) b.order⟩

def Simple (p : Problem P m) : Prop := p.H ≠ ⊤ → ¬ p.I ≤ fil p.H P.m (m+1)

lemma simple_iff : p.Simple ↔ (p.Hit → Grade p.H P.m m p.I) := by
  refine ⟨fun h a => ⟨a.order, h a.proper⟩, fun h ne le => ?_⟩
  exact (h ⟨le_m ne, le.trans (fil_anti (Nat.le_succ _))⟩).not_le le

lemma Simple.turn (hs : p.Simple) (h : Neat p.H) (a : p.Accept s.C) : (p.turn s).Simple :=
  fun ne hi => hs (s.proper_of_strict ne) (s.order_le h a.le a.order ne le_rfl hi)

lemma Simple.grade (hs : p.Simple) (a : p.Accept C) (ne : C ≠ ⊤) : Grade p.H C m p.I :=
  ⟨a.order, fun hi =>
    hs (a.hit ne).proper (hi.trans (fil_mono le_rfl (le_m ne)))⟩

lemma accept_jets (h : Neat p.H) (hc : Neat C) :
    p.Accept C ↔ jets p.H ((m:ℕ)-1) p.I ≤ C := by
  constructor
  · intro a
    exact ((a.flag h hc).detect_order' m.pos).mp a.order
  · intro hi
    have le := p.le.trans (le_jets.trans hi)
    exact ⟨le, (Flag.detect_order' ⟨h,hc,le⟩ m.pos).mpr hi⟩

/-- Exact test case: an actual smooth ideal raised to the marking power. -/
structure Pure (p : Problem P m) (W : Ideal P.A) : Prop where
  neat : Neat W
  le : p.H ≤ W
  eq : p.I = fil p.H W m

/-- Auxiliary constraint on centers used by the algorithm. -/
def Shield (p : Problem P m) (B : Border P) (C : Ideal P.A) : Prop :=
  B.Bare → C ≠ ⊤ → ∀ W, p.Pure W → C = W

variable {W : Ideal P.A}

lemma Pure.accept (hp : p.Pure W) : p.Accept W := ⟨hp.le, hp.eq.le⟩

lemma Pure.le_of_accept (hp : p.Pure W) (a : p.Accept C) (hc : Neat C) : W ≤ C := by
  by_cases ne : C = ⊤
  · rw [ne]; exact le_top
  intro x hx
  exact (hc.isPrime ne).mem_of_pow_mem m
    (a.sub (hp.eq.ge (pow_le_fil (Ideal.pow_mem_pow hx m))))

lemma Pure.unique (hp : p.Pure W) (hp' : p.Pure C) : W = C :=
  le_antisymm (hp.le_of_accept hp'.accept hp'.neat)
    (hp'.le_of_accept hp.accept hp.neat)

lemma Pure.grade (hp : p.Pure W) (h : Neat p.H) (hlt : p.H ≠ W)
    (a : p.Accept C) (hc : Neat C) (ne : C ≠ ⊤) :
    Grade p.H C m p.I := by
  have g := (hp.accept.flag h hp.neat).grade_one hlt (hp.le_of_accept a hc) ne
  rw [hp.eq]
  apply Grade.sup_left
  simpa only [mul_one] using g.pow (a.flag h hc) m

end Problem

abbrev Simulation (k : Type) [Field k] [CharZero k] (m n : ℕ+) :=
  ∀ {P : Place k}, Border P → Problem P m → Problem P n → Prop

structure IsBisim (R : Simulation k m n) : Prop where
  accept : ∀ ⦃P B p q⦄, @R P B p q →
    ∀ ⦃S C⦄, B.Center S C → (p.Accept C ↔ q.Accept C)
  turn : ∀ ⦃P B p q⦄, @R P B p q →
    ∀ ⦃Q : Place k⦄ ⦃B' : Border Q⦄ ⦃s S⦄,
      Cross B B' s S → p.Accept s.C → R B' (p.turn s) (q.turn s)

def Similar (B : Border P) (p : Problem P m) (q : Problem P n) : Prop :=
  ∃ R : Simulation k m n, IsBisim R ∧ R B p q

namespace Similar

lemma coinduct (R : Simulation k m n) (h : R B p q) (hr : IsBisim R) : Similar B p q :=
  ⟨R,hr,h⟩

lemma accept (h : Similar B p q) (hc : B.Center S C) : p.Accept C ↔ q.Accept C :=
  let ⟨_,hr,h⟩ := h
  hr.accept h hc

lemma hit (h : Similar B p q) : p.Hit ↔ q.Hit := h.accept B.center_max

lemma turn (h : Similar B p q) (x : Cross B B' s S) (a : p.Accept s.C) :
    Similar B' (p.turn s) (q.turn s) :=
  let ⟨R,hr,h⟩ := h
  ⟨R,hr,hr.turn h x a⟩

@[refl]
lemma refl : Similar B p p := by
  refine coinduct (fun _ p q => p = q) rfl ?_
  constructor
  · rintro _ _ _ _ rfl; intros; rfl
  · rintro _ _ _ _ rfl; intros; rfl

@[symm]
lemma symm (h : Similar B p q) : Similar B q p := by
  refine coinduct (fun B p q => Similar B q p) h ?_
  constructor
  · intro _ _ _ _ h _ _ hc
    exact (h.accept hc).symm
  · intro _ _ _ _ h _ _ _ _ x a
    exact h.turn x ((h.accept x.center).mpr a)

lemma trans {m' : ℕ+} {p' : Problem P m'}
    (h : Similar B p q) (h' : Similar B q p') : Similar B p p' := by
  refine coinduct (fun {P} B p p' => ∃ q : Problem P n, Similar B p q ∧ Similar B q p')
    ⟨_,h,h'⟩ ?_
  constructor
  · rintro _ _ _ _ ⟨_,h,h'⟩ _ _ hc
    exact (h.accept hc).trans (h'.accept hc)
  · rintro _ _ _ _ ⟨_,h,h'⟩ _ _ _ _ x a
    exact ⟨_, h.turn x a, h'.turn x ((h.accept x.center).mp a)⟩

lemma off (hp : Neat p.H) (hq : Neat q.H) (hn : ¬ p.Hit) (hn' : ¬ q.Hit) :
    Similar B p q := by
  refine coinduct (fun _ p q => Neat p.H ∧ Neat q.H ∧ ¬ p.Hit ∧ ¬ q.Hit) ⟨hp,hq,hn,hn'⟩ ?_
  constructor
  · rintro _ _ p q ⟨_,_,hn,hn'⟩ _ C _
    by_cases ne : C = ⊤
    · rw [ne]; exact iff_of_true p.accepts_top q.accepts_top
    exact iff_of_false (fun a => hn (a.hit ne)) (fun a => hn' (a.hit ne))
  · rintro _ _ p q ⟨hp,hq,hn,hn'⟩ _ _ s _ _ a
    have e : s.C = ⊤ := by_contra fun ne => hn (a.hit ne)
    have a' : q.Accept s.C := e ▸ q.accepts_top
    exact ⟨Problem.neat_turn hp a, Problem.neat_turn hq a',
      fun h => hn (Problem.hit_of_turn hp a h), fun h => hn' (Problem.hit_of_turn hq a' h)⟩

end Similar

end OAI.NumberTheory.Transcendence.Resolution
