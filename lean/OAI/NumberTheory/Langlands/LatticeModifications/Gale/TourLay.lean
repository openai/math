module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourPlan

/-!
# Laying notes in bands

Each of three hop layers is scheduled upwards from last to first
(starting from the bottom of its band, each note above successors).
We then combine the three layers.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open _root_.OAI.NumberTheory.Langlands.Witt Real
variable {p : Nat.Primes} {n : ℕ} {E D : Type} {W : World} {X : Sheet p}
  {b r : ℝ}
variable {F : Fuel} {L : Type} {Q t : ℝ}

namespace Hop

variable (Q b d : ℝ) (f : Bool)

def note (x : Hop p n E L) (v : List (Hop p n E L)) : Note p n E L :=
  ⟨x, f, d + stretch Q b (tally v rate) + Q * (b * x.rate), b * x.rate⟩

def lay : List (Hop p n E L) → List (Note p n E L)
  | [] => []
  | x :: v => note Q b d f x v :: lay v

variable (v : List (Hop p n E L))

lemma map_lay : (lay Q b d f v).map Note.hop = v := by
  induction v <;> simp [lay, note, *]

lemma fast {x} (hx : x ∈ lay Q b d f v) : x.fast = f := by
  induction v with
  | nil => simp [lay] at hx
  | cons a v ih =>
    rw [lay, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · exact ih hx

lemma score : tally (lay Q b d f v) Note.score = if f then tally v volt else 0 := by
  induction v with
  | nil => simp [lay]
  | cons x v ih =>
    rw [lay, tally.cons, ih]
    cases f <;> simp [Note.score, note]

lemma base_slow (k) : tally (lay Q b d false v) (Note.base k) = 0 := by
  induction v <;> simp [lay, *, Note.base, note]

variable {v}

lemma base {w} (h : List.Forall₂ Key v w) (k) :
    tally (lay Q b d f v) (Note.base k) = tally (lay Q b d f w) (Note.base k) := by
  induction h with
  | nil => rfl
  | @cons x y v w hx h ih =>
    have e : tally v rate = tally w rate := tally.eq h (fun _ _ h => h.rate)
    rw [lay, lay, tally.cons, tally.cons, ih]
    simp [Note.base, note, hx.step, hx.rate, e]

lemma lit {v : X.Pt → List (Hop p n E L)} (h : Tape (Lit X) v)
    (b : X.Pt → ℝ) (hb : ∀ z w, b z = b w) :
    Tape (Note.Lit X) (fun z => lay Q (b z) d f (v z)) := by
  refine h.induct ?_ ?_
  · simpa [lay] using (Tape.nil (P := Note.Lit (n := n) (E := E) (L := L) X))
  intro x v hx h ih
  simp_rw [lay]
  refine .cons ⟨hx, ?_, ?_⟩ ih
  · intro z w
    have e := h.pair (fun x y => x.rate = y.rate) z w (fun _ g => g.rate z w)
    have e' : tally (v z) rate = tally (v w) rate := tally.eq e fun _ _ => id
    simp [note, hb z w, hx.rate z w, e']
  · exact fun z w => by simp [note, hb z w, hx.rate z w]

lemma lo (x) (v : List (Hop p n E L)) :
    (note Q b d f x v).lo Q = d + stretch Q b (tally v rate) := by
  simp [Note.lo, note, Note.cap]

lemma hi (x) (v : List (Hop p n E L)) :
    (note Q b d f x v).hi Q = d + stretch Q b (tally (x::v) rate) := by
  simp [Note.hi, note, Note.cap, stretch]; ring

end Hop

namespace Note

structure Band (Q h l d e : ℝ) (v : List (Note p n E L)) : Prop where
  order : d ≤ e
  apart : v.Pairwise (split Q)
  air : ∀ x ∈ v, x.Air Q h l
  lower : ∀ x ∈ v, d ≤ x.lo Q
  upper : ∀ x ∈ v, x.hi Q ≤ e

lemma Band.append {h l d e d' e'} {v w : List (Note p n E L)}
    (hv : Band Q h l d e v) (hw : Band Q h l d' e' w)
    (gap : e' ≤ d) :
    Band Q h l d' e (v++w) where
  order := (hw.order.trans gap).trans hv.order
  apart := List.pairwise_append.mpr ⟨hv.apart, hw.apart,
    fun _ hx _ hy => (hw.upper _ hy).trans (gap.trans (hv.lower _ hx))⟩
  air _ hx := (List.mem_append.mp hx).elim (hv.air _) (hw.air _)
  lower _ hx := (List.mem_append.mp hx).elim
    (fun h => (hw.order.trans gap).trans (hv.lower _ h)) (hw.lower _)
  upper _ hx := (List.mem_append.mp hx).elim
    (hv.upper _) (fun h => (hw.upper _ h).trans (gap.trans hv.order))

end Note

namespace Hop.Pack

variable {v : List (Hop p n E L)} {R : ℝ}

lemma tail {x} (h : Pack (x::v) b R) : Pack v b R where
  good _ ha := h.good _ (by simp [ha])
  rate := le_trans (by rw [tally.cons]; exact le_add_of_nonneg_left (h.good _ (by simp)).rate) h.rate

lemma nonneg (h : Pack v b R) : 0 ≤ tally v Hop.rate := tally.nonneg fun _ hx => (h.good _ hx).rate

variable (h : Pack v b R) (hq : 0 ≤ Q) (hb : 0 ≤ b)
include h hq hb

variable {d : ℝ} {f : Bool}

lemma bounds {x} (hx : x ∈ lay Q b d f v) :
    x.Good ∧ d ≤ x.lo Q ∧ x.hi Q ≤ d + stretch Q b (tally v Hop.rate) := by
  induction v with
  | nil => simp [lay] at hx
  | cons a v ih =>
    have g := h.good a (by simp)
    rw [lay, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [lo, hi]
      exact ⟨⟨mul_nonneg hb g.rate, g.post⟩, le_add_of_nonneg_right
        (stretch.nonneg hq hb h.tail.nonneg), le_rfl⟩
    obtain ⟨a', b', c'⟩ := ih h.tail hx
    rw [tally.cons]
    exact ⟨a', b', c'.trans (add_le_add le_rfl
      (stretch.mono hq hb (le_add_of_nonneg_left g.rate)))⟩

lemma upper {x} (hx : x ∈ lay Q b d f v) : x.hi Q ≤ d + stretch Q b R :=
  (h.bounds hq hb hx).2.2.trans (add_le_add le_rfl (stretch.mono hq hb h.rate))

lemma apart : (lay Q b d f v).Pairwise (Note.split Q) := by
  induction v with
  | nil => simp [lay]
  | cons a v ih =>
    rw [lay, List.pairwise_cons]
    refine ⟨fun x hx => ?_, ih h.tail⟩
    rw [Note.split, lo]
    exact (h.tail.bounds hq hb hx).2.2

lemma band {H l e} (hd : 0 ≤ d)
    (he : d + stretch Q b R ≤ e) (hh : e ≤ H) (hl : f = false → e ≤ l) :
    Note.Band Q H l d e (lay Q b d f v) where
  order := (le_add_of_nonneg_right (stretch.nonneg hq hb (h.nonneg.trans h.rate))).trans he
  apart := h.apart hq hb
  air _ hx := by
    have g := h.bounds hq hb hx
    have u := (h.upper hq hb hx).trans he
    exact ⟨g.1, hd.trans g.2.1, u.trans hh, fun hf =>
      u.trans (hl ((fast _ _ _ _ _ hx).symm.trans hf))⟩
  lower _ hx := (h.bounds hq hb hx).2.1
  upper _ hx := (h.upper hq hb hx).trans he

lemma small {A} (he : d + stretch Q b R ≤ A) :
    ∀ x ∈ lay Q b d false v, x.Small A Q :=
  fun _ hx => ⟨fast _ _ _ _ _ hx, (h.upper hq hb hx).trans he⟩

omit hb in
lemma link {l} {w}
    (hw : List.Forall₂ (Link r) v w) (hr : 0 ≤ r)
    (hf : f = true → t * b = r)
    (hs : f = false → r ≤ b ∧ Q * (r * R) ≤ t * l) :
    List.Forall₂ (Note.Link Q l t) (lay Q b d f v) (lay Q b d f w) := by
  induction hw with
  | nil => simp [lay]
  | @cons x y v w hx hw ih =>
    rw [lay, lay]
    have n := (h.good x (by simp)).rate
    refine .cons ⟨rfl, hx.lane, ?_, ?_, r * x.rate, mul_nonneg hr n, ?_, ?_, hx.post⟩ (ih h.tail)
    · have e : tally v Hop.rate = tally w Hop.rate := tally.eq hw fun _ _ h => h.rate
      simp [note, e, hx.rate]
    · simp [note, hx.rate]
    · intro hf'
      apply le_of_eq
      change Q * (r * _) = t * (Q * (b * x.rate))
      rw [← hf hf']
      ring
    · intro hf'
      have a := hs hf'
      have le := h.rate
      rw [tally.cons] at le
      have le := (le_add_of_nonneg_right h.tail.nonneg).trans le
      constructor
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a.1 n) hq
      · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le hr) hq).trans a.2

end Hop.Pack

namespace Plan

variable (W F Q) (x : Plan p n E L)

def first := Hop.lay Q W.U (F.reserve Q W.U) true x.core
def second := Hop.lay Q W.P (stretch Q W.P F.slow) false x.spur
def third := Hop.lay Q x.cost 0 false x.app
def schedule := x.first W F Q ++ x.second W F Q ++ x.third Q

lemma hops_schedule : (x.schedule W F Q).map Note.hop = x.hops := by
  simp [schedule, first, second, third, Hop.map_lay, hops]

lemma score_schedule : tally (x.schedule W F Q) Note.score = x.score := by
  simp [schedule, first, second, third, Hop.score, score]

variable {x}

lemma Key.schedule_eq {y} (h : Key x y) (k) :
    tally (x.schedule W F Q) (Note.base k) = tally (y.schedule W F Q) (Note.base k) := by
  simp [schedule, first, second, third, Hop.base_slow, Hop.base _ _ _ _ h]

lemma Bare.scheduled (h : x.Bare) : ∀ a ∈ x.schedule W F Q, a.Bare := by
  simp only [schedule, first, second, third, h.spur, h.app, Hop.lay, List.append_nil]
  intro a ha
  refine ⟨Hop.fast _ _ _ _ _ ha, h.core _ ?_⟩
  simpa [Hop.map_lay] using List.mem_map_of_mem (f := Note.hop) ha

lemma Lit.scheduled {x : X.Pt → Plan p n E L} (h : Lit X x) :
    Tape (Note.Lit X) fun z => (x z).schedule W F Q :=
  .append (.append (Hop.lit _ _ _ h.core _ (by simp))
    (Hop.lit _ _ _ h.spur _ (by simp))) (Hop.lit _ _ _ h.app _ h.cost)

variable {W F Q} (hw : W.Ok) (hf : F.Ok) (hq : 0 ≤ Q)
include hw hf hq

lemma Legal.scheduled (h : x.Legal W F) :
    Note.Valid Q (F.gear W Q) (x.schedule W F Q) := by
  have lp : F.reserve Q W.P ≤ (F.gear W Q).l := hf.mono hq hw.P.2
  have b := (hf.half hq hw.P.1).trans lp
  have up := hf.le_gear hw hq
  have g : Note.Band Q (F.gear W Q).h (F.gear W Q).l 0 (F.gear W Q).h
      (x.schedule W F Q) := by
    refine .append (.append
      (h.core.band hq hw.budget.le (hf.reserve_nonneg hq hw.budget.le) le_rfl le_rfl (by simp))
      (h.spur.band hq hw.P.1 (stretch.nonneg hq hw.P.1 hf.slow) ?_ (lp.trans up) (fun _ => lp))
      lp)
      (h.app.band hq h.cost.1 le_rfl ?_ (b.trans up) (fun _ => b)) le_rfl
    · rw [Fuel.reserve, two_mul]
    · rw [zero_add]; exact stretch.budget hq h.cost.2 hf.slow
  refine ⟨?_, g.air, g.apart⟩
  have c := h.count
  rwa [← x.hops_schedule W F Q, List.length_map] at c

lemma Link.scheduled {y} (hr : r ∈ Set.Icc 0 W.P) (hx : x.Legal W F) (hy : y.Legal W F)
    (h : Link W r x y) :
    Note.Match Q (F.gear W Q).l (W.t r) (x.schedule W F Q) (y.schedule W F Q) := by
  have c : List.Forall₂ (Note.Link Q (F.gear W Q).l (W.t r))
      (x.first W F Q) (y.first W F Q) :=
    hx.core.link hq h.core hr.1 (fun _ => hw.t_eq r) (by simp)
  have a : ∀ z ∈ y.third Q, z.Small (W.t r * (F.gear W Q).l) Q := by
    refine hy.app.small hq hy.cost.1 ?_
    rw [hw.t_reserve, zero_add]
    exact (stretch.budget hq h.cost hf.slow).trans (hf.half hq hr.1)
  have e : x.third Q = [] := by rw [third, h.app, Hop.lay]
  rw [schedule, e, List.append_nil, schedule]
  rcases h.spur with ⟨rfl, e'⟩|s
  · rw [second, e', Hop.lay, List.append_nil]
    refine ⟨_, _, List.append_assoc .., c, fun z hz => ?_⟩
    rcases List.mem_append.mp hz with hz | hz
    · refine hy.spur.small hq hw.P.1 ?_ z hz
      rw [hw.t_reserve, Fuel.reserve, two_mul]
    · exact a z hz
  · refine ⟨_, _, rfl, List.rel_append c (hx.spur.link hq s hr.1 (by simp) (fun _ => ⟨hr.2, ?_⟩)), a⟩
    rw [hw.t_reserve]
    apply le_trans _ (hf.half hq hr.1)
    rw [stretch, two_mul]
    exact le_add_of_nonneg_right (mul_nonneg hq (mul_nonneg hr.1 hf.slow))

end Plan

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
