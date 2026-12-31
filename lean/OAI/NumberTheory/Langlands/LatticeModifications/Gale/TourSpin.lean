module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourAxle
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourLay

/-!
# Traversing

Emit a bell per note via a rotor, threading the axle (position and
two backing frames) as state. Hot/cold flips the direction of the
joins: exactly the paired paths forming a pass.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Fr Matrix _root_.OAI.NumberTheory.Langlands.Witt
variable {p : Nat.Primes} {n : ℕ} {E L ι : Type} [Fintype ι] [DecidableEq ι]
  {s : Shelf ι n E L} {X : Sheet p}

namespace Rotor
variable (R : Rotor p n E L ι) (a : Axle p n E L ι)

def bells : Axle p n E L ι → List (Note p n E L) → List (Bell p ι)
  | _, [] => []
  | g, x :: v => R.bell g x :: bells (R.next g x.hop) v

def stop : Axle p n E L ι → List (Note p n E L) → Axle p n E L ι
  | g, [] => g
  | g, x :: v => stop (R.next g x.hop) v

def pass (s : Shelf ι n E L) (m : Fr p ι) (v : List (Note p n E L)) : Pass p ι where
  first := (R.stop a v).frame s true
  mid := m
  last := (R.stop a v).frame s false
  bells := R.bells a v

/-- Conditions that ensure travel. -/
structure Open (a : Axle p n E L ι) (v : List (Note p n E L)) (d : Places p n E L) : Prop where
  route : Hop.Route a.pos (v.map Note.hop) d
  good : ∀ x ∈ v, x.Good

variable {a} {x : Note p n E L} {v : List (Note p n E L)} {d : Places p n E L}

lemma Open.head (h : Open a (x::v) d) : x.Good ∧ x.hop.Ready a.pos :=
  ⟨h.good _ (by simp), ((Hop.route_cons ..).mp h.route).1⟩

lemma Open.tail (h : Open a (x::v) d) : Open (R.next a x.hop) v d :=
  ⟨((Hop.route_cons ..).mp h.route).2, fun _ hx => h.good _ (by simp [hx])⟩

lemma Open.end_pos (h : Open a v d) : (R.stop a v).pos = d := by
  induction v generalizing a with
  | nil =>
    rw [stop]
    exact (Hop.route_nil ..).mp h.route
  | cons x v ih =>
    rw [stop]
    exact ih (h.tail R)

open Pass Ribbon

lemma join_cat {b} {v w : List (Bell p.val ι)} {U M L}
    (h : Joins (side b) v U M) (g : Joins (side b) w M L) :
    Joins (side b) (v++w) U L := by
  induction v generalizing U with
  | nil => rw [Joins] at h; simpa [h]
  | cons x v ih =>
    rw [Joins] at h
    rw [List.cons_append, Joins]
    exact ⟨h.1, h.2.1, ih h.2.2⟩

namespace Sound
variable {R} (hr : R.Sound s)
include hr

lemma joins (h : Open a v d) :
    Joins (side true) (R.bells a v).reverse (deck ((R.stop a v).frame s true))
      (deck (a.frame s true)) ∧
    Joins (side false) (R.bells a v) (deck (a.frame s false))
      (deck ((R.stop a v).frame s false)) := by
  induction v generalizing a with
  | nil => simp [bells, Joins, stop]
  | cons x v ih =>
    have g := hr.tone h.head.1.post h.head.2
    obtain ⟨t, u⟩ := ih (h.tail R)
    rw [bells, List.reverse_cons, stop]
    refine ⟨join_cat t ?_, ?_⟩
    · rw [Joins, Joins]
      exact ⟨g.hot.1, (R.ear a x.hop true).fit, g.hot.2⟩
    · rw [Joins]
      refine ⟨g.cold.1, (R.ear a x.hop false).fit, ?_⟩
      rw [← g.cold.2] at u
      exact u

end Sound

def Echo (s : Shelf ι n E L) (x : Note p n E L) (b : Bell p ι) :=
  ∃ a, R.Tone s x.budget a x.hop ∧ b = R.bell a x

namespace Sound
variable {R} (hr : R.Sound s)
include hr

lemma echoes (h : Open a v d) :
    List.Forall₂ (R.Echo s) v (R.bells a v) := by
  induction v generalizing a with
  | nil => simp [bells]
  | cons x v ih =>
    rw [bells]
    exact .cons ⟨_, hr.tone h.head.1.post h.head.2, rfl⟩ (ih (h.tail R))

omit hr in section
variable {α β : Type} {E' : α → β → Prop} {l : List α} {k : List β}

lemma all {P : α → Prop} {Q : β → Prop} (e : List.Forall₂ E' l k)
    (h : ∀ x ∈ l, P x) (g : ∀ x y, E' x y → P x → Q y) :
    ∀ y ∈ k, Q y := by
  induction e with
  | nil => simp
  | cons e _ ih =>
    rw [List.forall_mem_cons] at h ⊢
    exact ⟨g _ _ e h.1, ih h.2⟩

lemma pairs {P : α → α → Prop} {Q : β → β → Prop} (e : List.Forall₂ E' l k)
    (h : l.Pairwise P) (g : ∀ x y u v, E' x y → E' u v → P x u → Q y v) :
    k.Pairwise Q := by
  induction e with
  | nil => simp
  | cons e t ih =>
    rw [List.pairwise_cons] at h ⊢
    exact ⟨all t h.1 (fun _ _ => g _ _ _ _ e), ih h.2⟩

end

local notation "Q" => Bell.factor ι

lemma valid (h : Open a v d) {g} (hv : Note.Valid Q g v)
    {m} (hm : ∀ b, deck m = deck (a.frame s b)) :
    (R.pass a s m v).Valid g.k g.h g.l where
  count := by
    change (R.bells a v).length + _ ≤ _
    simpa [pass, ← (hr.echoes h).length_eq] using hv.count
  fit := by
    rw [fit_iff]
    obtain ⟨t, u⟩ := hr.joins h
    rw [← hm] at t u
    exact ⟨t, u⟩
  air := all (hr.echoes h) hv.air (by rintro x _ ⟨_, g, rfl⟩ hx; exact air hx g)
  apart := pairs (hr.echoes h) hv.apart
    (by rintro x _ y _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩; exact id)

lemma plain (h : Open a v d) (hb : ∀ x ∈ v, x.Bare) (m) :
    (R.pass a s m v).Plain :=
  all (hr.echoes h) hb (by rintro x _ ⟨_, g, rfl⟩ hx; exact Rotor.plain g hx)

lemma base (h : Open a v d) (m) :
    (R.pass a s m v).base = tally v (Note.base R.load) :=
  (tally.eq (hr.echoes h) (k := Bell.base)
    (by rintro x _ ⟨_, g, rfl⟩; exact (Rotor.base g).symm)).symm

lemma score (h : Open a v d) (m) :
    (R.pass a s m v).score = tally v Note.score :=
  (tally.eq (hr.echoes h) (k := Bell.score)
    (by rintro x _ ⟨_, g, rfl⟩; exact (Rotor.score g).symm)).symm

lemma pass_link (h : Open a v d) {l t u e} (h' : Open a u e)
    (g : Note.Match Q l t v u) (m m') :
    Pass.Link l t (R.pass a s m v) (R.pass a s m' u) := by
  unfold Pass.Link
  simp only [pass]
  obtain ⟨w, k, rfl, g, hk⟩ := g
  induction g generalizing a with
  | nil =>
    rw [List.nil_append] at h' ⊢
    rw [bells]
    exact ⟨[], _, rfl, .nil,
      all (hr.echoes h') hk (by rintro _ _ ⟨_, _, rfl⟩; exact id)⟩
  | @cons x y v w g _ ih =>
    rw [List.cons_append] at h' ⊢
    rw [bells, bells]
    obtain ⟨j, c⟩ := hr.link g h.head.1 h'.head.1 h.head.2
    have hv := h.tail R
    rw [c] at hv ⊢
    obtain ⟨w', k', e, j', s'⟩ := ih hv (h'.tail R)
    exact ⟨_::w', k', by rw [e, List.cons_append], .cons j j', s'⟩

lemma ring_bells (a : X.Pt → Axle p n E L ι) (ha : Axle.Stet a)
    {v} {d : X.Pt → Places p n E L} (hv : Tape (Note.Lit X) v) (h : ∀ z, Open (a z) (v z) (d z)) :
    Tape (Bell.Ringing X) (fun z => R.bells (a z) (v z)) ∧
    Axle.Stet (fun z => R.stop (a z) (v z)) := by
  revert a
  refine hv.induct ?_ ?_
  · intros a ha _
    simp only [bells, stop]
    exact ⟨.nil, ha⟩
  · intro x v hx _ ih a ha h
    simp only [bells, stop]
    obtain ⟨g, f⟩ := hr.ring hx ha (fun z => (h z).head.1) (fun z => (h z).head.2)
    obtain ⟨u, v⟩ := ih _ f (fun z => (h z).tail R)
    exact ⟨.cons g u, v⟩

lemma ringing {a : X.Pt → Axle p n E L ι} (ha : Axle.Stet a)
    {v} {d : X.Pt → Places p n E L}
    (hv : Tape (Note.Lit X) v) (h : ∀ z, Open (a z) (v z) (d z))
    (hd : ∀ i, Gleam X (fun z => d z i)) (m : X.Pt → Fr p ι) :
    Pass.Ringing X fun z => R.pass (a z) s (m z) (v z) := by
  obtain ⟨u, g⟩ := hr.ring_bells _ ha hv h
  have w := g.shine (by simp_rw [fun z => (h z).end_pos R]; exact hd) s
  exact ⟨w _, w _, u⟩

end Sound
end Rotor

variable {W : World} {F : Fuel} {r : ℝ}

structure Flight (p : Nat.Primes) (n : ℕ) (E L ι : Type) [Fintype ι] [DecidableEq ι] where
  plan : Plan p n E L
  mid : Fr p ι
  anchor : Fr p ι
  start : Places p n E L
  dest : Places p n E L

namespace Flight
variable (x : Flight p n E L ι)

structure Legal (s : Shelf ι n E L) (W : World) (F : Fuel) : Prop where
  plan : x.plan.Legal W F
  route : Hop.Route x.start x.plan.hops x.dest
  deck : Fr.deck x.mid = Fr.deck (aloft s x.anchor x.start)

structure Link (W : World) (r : ℝ) (x y : Flight p n E L ι) : Prop where
  plan : Plan.Link W r x.plan y.plan
  anchor : x.anchor = y.anchor
  start : x.start = y.start

structure Lit (X : Sheet p) (x : X.Pt → Flight p n E L ι) : Prop where
  plan : Plan.Lit X fun z => (x z).plan
  anchor (z w) : (x z).anchor = (x w).anchor
  dest (i) : Gleam X fun z => (x z).dest i

def axle : Axle p n E L ι := ⟨x.start, fun _ => x.anchor⟩

end Flight

structure Pilot (p : Nat.Primes) (s : Shelf ι n E L) (W : World) (F : Fuel) where
  rotor : Rotor p n E L ι
  sound : rotor.Sound s
  world : W.Ok
  fuel : F.Ok

lemma factor_nonneg (ι : Type) [Fintype ι] : 0 ≤ Bell.factor ι := by
  linarith [Rotor.factor ι]

namespace Pilot
variable (P : Pilot p s W F) {x y : Flight p n E L ι}

local notation "Q" => Bell.factor ι

def fly (x : Flight p n E L ι) : Pass p ι :=
  P.rotor.pass x.axle s x.mid (x.plan.schedule W F Q)

include P

lemma valid_notes (hx : x.Legal s W F) :
    Note.Valid Q (F.gear W Q) (x.plan.schedule W F Q) :=
  hx.plan.scheduled P.world P.fuel (factor_nonneg ι)

lemma possible (hx : x.Legal s W F) :
    Rotor.Open x.axle (x.plan.schedule W F Q) x.dest where
  route := by rw [Plan.hops_schedule]; exact hx.route
  good _ h := ((P.valid_notes hx).air _ h).good

lemma valid (hx : x.Legal s W F) :
    (P.fly x).Valid (F.gear W Q).k (F.gear W Q).h (F.gear W Q).l :=
  P.sound.valid (P.possible hx) (P.valid_notes hx) (fun _ => hx.deck)

lemma plain (hx : x.Legal s W F) (b : x.plan.Bare) : (P.fly x).Plain :=
  P.sound.plain (P.possible hx) (b.scheduled _ _ _) _

lemma score (hx : x.Legal s W F) : (P.fly x).score = x.plan.score :=
  (P.sound.score (P.possible hx) _).trans (Plan.score_schedule ..)

lemma flat (hx : x.Legal s W F) (hy : y.Legal s W F) (h : x.plan.Key y.plan) :
    (P.fly x).base = (P.fly y).base := by
  rw [fly, fly, P.sound.base (P.possible hx), P.sound.base (P.possible hy)]
  exact h.schedule_eq ..

lemma link (hr : r ∈ Set.Icc 0 W.P) (hx : x.Legal s W F) (hy : y.Legal s W F)
    (j : Flight.Link W r x y) :
    Pass.Link (F.gear W Q).l (W.t r) (P.fly x) (P.fly y) := by
  have e : x.axle = y.axle := by simp [Flight.axle, j.start, j.anchor]
  have g := P.possible hx
  rw [e] at g
  rw [fly, fly, e]
  exact P.sound.pass_link g (P.possible hy)
    (j.plan.scheduled P.world P.fuel (factor_nonneg _) hr hx.plan hy.plan) _ _

lemma ringing {x : X.Pt → Flight p n E L ι}
    (g : Flight.Lit X x) (hx : ∀ z, (x z).Legal s W F) :
    Pass.Ringing X fun z => P.fly (x z) :=
  P.sound.ringing (a := fun z => (x z).axle) (fun z w => funext fun _ => g.anchor z w)
    (g.plan.scheduled W F Q) (fun z => P.possible (hx z)) g.dest _

end Pilot

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
