module

public import OAI.NumberTheory.Langlands.AbelSbBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Page
import OAI.NumberTheory.Langlands.PPTerm.TermNormal
import OAI.NumberTheory.Langlands.PP.Prod

/-!
# Signed degree, shared bookkeeping for generic and local
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open scoped Ac

class Calibrate (C : Ac.{0}) [Abel C] where
  wt {X : C} : Sb X → ℝ
  bot (X) : wt (⊥ : Sb X) = 0
  modular {X} (x y : Sb X) : wt (x ⊔ y) + wt (x ⊓ y) = wt x + wt y
  add {X Y} (f : Mor X Y) (x : Sb X) :
    wt (f.push x) + wt (x ⊓ f.ker) = wt x

export Calibrate (wt)

variable {C : Ac.{0}} [Abel C] [Calibrate C] {X Y : C}

def Tidy (X : C) : Prop := StrictMono (wt : Sb X → ℝ)

lemma Tidy.mono (h : Tidy X) : Monotone (wt : Sb X → ℝ) := StrictMono.monotone h

lemma Tidy.eq (h : Tidy X) {x y : Sb X} (le : x ≤ y) (ge : wt y ≤ wt x) : x = y := by
  by_contra ne
  exact (h (lt_of_le_of_ne le ne)).not_ge ge

lemma wt_monic {f : Mor X Y} (h : f.Monic) (x) : wt (f.push x) = wt x := by
  simpa [h.ker,Calibrate.bot] using Calibrate.add f x

def bite (x y : Sb X) : ℝ := wt x - wt (x ⊓ y)

lemma bite_eq (x y : Sb X) : bite x y = wt (x ⊔ y) - wt y := by
  rw [bite]
  linarith only [Calibrate.modular x y]

lemma bite_gc (f : Mor X Y) (x y) : bite (f.push x) y = bite x (f.pull y) := by
  have h := Calibrate.add f (x ⊓ f.pull y)
  rw [f.push_inf_pull, inf_assoc, inf_eq_right.mpr (f.ker_le_pull _)] at h
  unfold bite
  linarith only [h, Calibrate.add f x]

namespace Tidy

variable (h : Tidy X)
include h

lemma wt_nonneg (x : Sb X) : 0 ≤ wt x := by
  rw [← Calibrate.bot X]
  exact h.mono bot_le

lemma bite_nonneg (x y : Sb X) : 0 ≤ bite x y :=
  sub_nonneg.mpr (h.mono inf_le_left)

lemma bite_nonpos {x y : Sb X} : bite x y ≤ 0 ↔ x ≤ y := by
  rw [bite, sub_nonpos]
  exact ⟨fun hh => (h.eq inf_le_left hh) ▸ (inf_le_right : x ⊓ y ≤ y), fun le =>
    (congrArg wt (inf_eq_left.mpr le)).ge⟩

lemma bite_mono {x y : Sb X} (le : x ≤ y) (z) : bite x z ≤ bite y z := by
  rw [bite_eq, bite_eq]
  exact sub_le_sub_right (h.mono (sup_le_sup le le_rfl)) _

lemma bite_anti {y z : Sb X} (le : y ≤ z) (x) : bite x z ≤ bite x y :=
  sub_le_sub_left (h.mono (inf_le_inf le_rfl le)) _

lemma bite_triangle (x y z : Sb X) : bite x z ≤ bite x y + bite y z := by
  have h₁ := h.bite_anti (le_sup_right : y ≤ z ⊔ y) x
  rw [bite_eq] at h₁
  rw [bite_eq x z, bite_eq y z, sup_comm y z]
  linarith only [h₁, h.mono (sup_le_sup le_rfl le_sup_left : x ⊔ z ≤ x ⊔ (z ⊔ y))]

lemma bite_push (f : Mor X Y) (x y) : bite (f.push x) (f.push y) ≤ bite x y := by
  rw [bite_gc]
  exact h.bite_anti (Mor.push_le_iff.mp le_rfl) x

end Tidy

open ArithmeticIntersections

variable {R : Arith}

instance : Calibrate R.C where
  wt x := R.deg x.obj
  bot := R.deg_bot
  modular := R.deg_sup_add_deg_inf
  add f x := by rw [R.deg_push]; abel

lemma wt_deg {X : R.C} (x : Sb X) : wt x = R.deg x.obj := rfl

lemma tidy_deg (X : R.C) [Arith.IsTorsion X] : Tidy X :=
  R.deg_strictMono

instance : Calibrate R.G where
  wt := rk
  bot := Sb.rk_bot
  modular := (len _).modular
  add := (len _).sb_push_add

lemma wt_rk {X : R.G} (x : Sb X) : wt x = rk x := rfl

lemma tidy_rk (X : R.G) : Tidy X := Ranked.rk_strictMono

end OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Two-note bite probes
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open scoped Ac

variable {D C : Ac.{0}} {V : D → Type}

/-- Basic products of PP variables and constants. -/
inductive Chord (V : D → Type) : D → Type
| top {a} : Chord V a
| bot {a} : Chord V a
| var {a} (x : V a) : Chord V a
| pair {a b} : Chord V a → Chord V b → Chord V (bip a b)

def Chord.term : ∀ {a}, Chord V a → PPTerm V a
  | _, .top => .top
  | _, .bot => .bot
  | _, .var x => .var x
  | _, .pair x y => .inf (.pre bip.fst x.term) (.pre bip.snd y.term)

/-- Studying a general term reduces to studying the interval from
`Chord` (low) to `range(matrix) ⊔ Chord` (high). -/
structure Chime (V : D → Type) where
  src : D
  dst : D
  mat : Mor src dst
  chord : Chord V dst

namespace Chime

variable (q : Chime V)

abbrev x : PPTerm V q.dst := .map q.mat .top
abbrev y : PPTerm V q.dst := q.chord.term
abbrev xy : PPTerm V q.dst := .sup q.y q.x

variable [Abel C]

lemma range (A : Page V C) : A.term q.x = (A.base.map q.mat).range :=
  Mor.push_top _

lemma sup (A : Page V C) : A.term q.xy = A.term q.y ⊔ A.term q.x := rfl

variable [Calibrate C]

def delta (A : Page V C) : ℝ := bite (A.term q.x) (A.term q.y)

lemma delta_eq (A : Page V C) : q.delta A = wt (A.term q.xy) - wt (A.term q.y) := by
  rw [delta, bite_eq, sup, sup_comm]

def rel (A : Page V C) (z : Sb (A.base q.dst)) : ℝ :=
  bite (A.term q.x) (A.term q.y ⊔ z)

end Chime

/-! Normal form. -/

private def chordOcc : (o : PPOccs V) → Chord V o.wire
  | .empty => .top
  | .var x => .var x
  | .pair x y => .pair (chordOcc x) (chordOcc y)

private lemma chordOcc_term (o : PPOccs V) : (chordOcc o).term = o.term := by
  induction o with
  | empty => rfl
  | var => rfl
  | pair a b ha hb => rw [chordOcc, Chord.term, ha, hb]; rfl

private lemma ker_aux (S : PP D) {a b : D} (g : Mor a b) (i : Mor b a)
    (h : i ≫ₐ g = aid _) :
    S.pre g ⊥ = S.map (aid _ + -(g ≫ₐ i)) ⊤ := by
  apply le_antisymm
  · have h₁ := S.map_add_le (aid _ + -(g ≫ₐ i)) (g ≫ₐ i) (S.pre g ⊥)
    rw [add_assoc, neg_add_cancel, add_zero, S.map_aid, S.map_seq, S.map_pre, inf_bot_eq,
      S.map_bot, sup_bot_eq] at h₁
    exact h₁.trans (S.map_mono _ le_top)
  · rw [←S.map_le_iff, ←S.map_seq, Mor.add_seq,
      Mor.neg_seq, Mor.seq_assoc, h]
    simp


open bip

lemma chime_term {a} (t : PPTerm V a) :
    ∃ (q : Chime V) (f : Mor a q.dst), ∀ (E : Ac.{0}) [Abel E] (A : Page V E),
      A.term t = (A.base.map f).pull (A.term q.xy) := by
  obtain ⟨b, c, f, g, h⟩ := t.exists_pre_map
  let p := desc (aid b) g
  let k := aid _ + -(p ≫ₐ inl)
  let y := Chord.pair (Chord.bot (a := b)) (.pair (chordOcc t.occs) (.top (a := c)))
  refine ⟨⟨_,_,k,y⟩, f ≫ₐ inl, ?_⟩
  intro E _ A
  let S := A.base.pp
  change t.eval (S := S.toRawPP) A.atVar = S.pre _ (y.term.eval A.atVar ⊔ S.map k ⊤)
  dsimp [y]
  rw [h S A.atVar, Chord.term, Chord.term, Chord.term, chordOcc_term]
  change _ = S.pre _ (S.prod ⊥ (S.prod (t.occs.term.eval (S := S.toRawPP) A.atVar) ⊤) ⊔ S.map k ⊤)
  rw [←ker_aux S p inl (by simp [p]), sup_comm, ←S.pre_map, ←S.pre_seq, Mor.seq_assoc,
    show inl ≫ₐ p = _ from inl_desc .., Mor.seq_aid, S.bot_prod, ←S.map_seq,
    show inr ≫ₐ p = _ from inr_desc .., PPOccs.eval_term (S := S.toRawPP) A.atVar]

abbrev Chime.plus (q : Chime V) {a} (f : Mor a q.dst) : Chime V :=
  ⟨_,_,desc q.mat f, q.chord⟩

section
variable [Abel C] [Calibrate C]

lemma Chime.delta_plus (q : Chime V) {a} (f : Mor a q.dst) (A : Page V C) :
    (q.plus f).delta A = q.delta A + bite ((A.base.map f).push ⊤) (A.term q.xy) := by
  let S := A.base.pp
  have h : S.map (q.plus f).mat ⊤ = S.map q.mat ⊤ ⊔ S.map f ⊤ := by
    change S.map (desc ..) ⊤ = _
    rw [←S.prod_top_top, S.map_desc_prod]
  change bite (A.term (q.plus f).x) (A.term q.y) = _
  change A.term (q.plus f).x = A.term q.x ⊔ (A.base.map f).push ⊤ at h
  rw [bite_eq, q.delta_eq, h, q.sup, bite_eq, sup_comm _ (A.term q.y), ← sup_assoc,
    sup_comm _ ((A.base.map f).push ⊤)]
  abel

lemma chime_rank {a} (t : PPTerm V a) :
    ∃ q r : Chime V, ∀ (E : Ac.{0}) [Abel E] [Calibrate E] (A : Page V E),
      wt (A.term t) = wt (A.term .top : Sb (A.base a)) + (q.delta A - r.delta A) := by
  obtain ⟨q, f, h⟩ := chime_term t
  refine ⟨q, q.plus f, fun E _ _ A => ?_⟩
  rw [h, q.delta_plus, bite_gc, bite, top_inf_eq]
  change _ = wt (⊤ : Sb _) + _
  abel

end

namespace Page

variable [Abel C]
variable (A B : Page V C)

structure Enters (f : AT A.base B.base) : Prop where
  monic (a) : (f.app a).Monic
  pull {a} (x : V a) : (f.app a).pull (B.atVar x) = A.atVar x

structure Leaves (f : AT A.base B.base) : Prop where
  epic (a) : (f.app a).Epic
  push {a} (x : V a) : (f.app a).push (A.atVar x) = B.atVar x

lemma pair_pre {a b} (x : Chord V a) (y : Chord V b) :
    A.term (x.pair y).term =
    (A.base.map fst).pull (A.term x.term) ⊓ (A.base.map snd).pull (A.term y.term) := rfl

lemma pair_map {a b} (x : Chord V a) (y : Chord V b) :
    A.term (x.pair y).term =
    (A.base.map inl).push (A.term x.term) ⊔ (A.base.map inr).push (A.term y.term) :=
  A.base.pp.prod_eq_sup _ _

variable {A B} {f : AT A.base B.base}

lemma Enters.sends (h : A.Enters B f) : A.Sends B f :=
  fun _ x => Mor.push_le_iff.mpr (h.pull x).ge

lemma Leaves.sends (h : A.Leaves B f) : A.Sends B f :=
  fun _ x => (h.push x).le

lemma Enters.chord (h : A.Enters B f) {a} (x : Chord V a) :
    (f.app a).pull (B.term x.term) = A.term x.term := by
  induction x with
  | var x => exact h.pull x
  | top => exact Mor.pull_top _
  | bot => exact (Mor.pull_bot _).trans (h.monic _).ker
  | pair x y hx hy =>
    rw [pair_pre, pair_pre, Mor.pull_inf,
      ← Mor.seq_pull, ← f.natural, Mor.seq_pull, hx,
      ← Mor.seq_pull, ← f.natural, Mor.seq_pull, hy]

lemma Leaves.chord (h : A.Leaves B f) {a} (x : Chord V a) :
    (f.app a).push (A.term x.term) = B.term x.term := by
  induction x with
  | var x => exact h.push x
  | top => exact (Mor.push_top _).trans (h.epic _).range
  | bot => exact Mor.push_bot _
  | pair x y hx hy =>
    rw [pair_map, pair_map, Mor.push_sup,
      ← Mor.seq_push, f.natural, Mor.seq_push, hx,
      ← Mor.seq_push, f.natural, Mor.seq_push, hy]

lemma Leaves.mat (h : A.Leaves B f) (q : Chime V) :
    (f.app q.dst).push (A.term q.x) = B.term q.x := by
  change (f.app q.dst).push ((A.base.map q.mat).push ⊤) = _
  rw [← Mor.seq_push, f.natural, Mor.seq_push, Mor.push_top, (h.epic _).range]
  rfl

variable [Calibrate C]

lemma wt_add_range {M N : C} (i : Mor M N) (x : Sb N) :
    wt (x ⊔ i.range) = wt x + (wt (⊤ : Sb M) - wt (i.pull x)) := by
  have h := bite_gc i ⊤ x
  rw [Mor.push_top, bite_eq, sup_comm, bite, top_inf_eq] at h
  linarith

lemma rel_eq (q : Chime V) (A : Page V C) (z) :
    q.rel A z = wt (A.term q.xy ⊔ z) - wt (A.term q.y ⊔ z) := by
  rw [Chime.rel, bite_eq, ← sup_assoc, sup_comm (A.term q.x), q.sup]

lemma Enters.rel (h : A.Enters B f) (q : Chime V) :
    q.rel B (f.app _).range = q.delta B +
      (wt (A.term q.y) - wt ((f.app _).pull (B.term q.xy))) := by
  rw [rel_eq, wt_add_range, wt_add_range, h.chord q.chord, q.delta_eq]
  abel

def Clean (A : Page V C) : Prop := ∀ a, Tidy (A.base a)

lemma Enters.delta_le (h : A.Enters B f) (ca : A.Clean) (q : Chime V) :
    q.delta A + q.rel B (f.app _).range ≤ q.delta B := by
  rw [h.rel, q.delta_eq]
  linarith only [(ca _).mono (Mor.push_le_iff.mp (h.sends.term q.xy))]

lemma Enters.pull_all (h : A.Enters B f)
    (ca : A.Clean) (k : ∀ q : Chime V, q.delta B ≤ q.delta A + q.rel B (f.app _).range)
    {a} (t : PPTerm V a) :
    (f.app a).pull (B.term t) = A.term t := by
  obtain ⟨q,g,e⟩ := chime_term t
  have m := k q
  rw [h.rel, q.delta_eq A] at m
  have e₀ := (ca _).eq (Mor.push_le_iff.mp (h.sends.term q.xy)) (by linarith only [m])
  rw [e, e, ←Mor.seq_pull, ←f.natural, Mor.seq_pull, ← e₀]

lemma wt_ses {M N K : C} {i : Mor M N} {j : Mor N K} (h : ShortExactA i j)
    (x : Sb N) : wt x = wt (i.pull x) + wt (j.push x) := by
  have ker : j.ker = i.range := by
    ext y
    exact h.exact y
  rw [← wt_monic h.monic,
    Mor.push_pull, ←ker, add_comm, Calibrate.add]

/-- A short exact sequence of pages, exact also at every variable. -/
structure Bar (A B H : Page V C) where
  f : AT A.base B.base
  g : AT B.base H.base
  enters : A.Enters B f
  leaves : B.Leaves H g
  short (a) : ShortExactA (f.app a) (g.app a)

namespace Bar

variable {H : Page V C} (s : Bar A B H)

include s in
lemma wt_chord {a} (x : Chord V a) :
    wt (B.term x.term) = wt (A.term x.term) + wt (H.term x.term) := by
  rw [wt_ses (s.short _), s.enters.chord, s.leaves.chord]

lemma rel (q : Chime V) :
    q.rel B (s.f.app _).range = q.delta H := by
  have ker : (s.g.app q.dst).ker = (s.f.app q.dst).range := by
    ext y
    exact (s.short _).exact y
  rw [Chime.rel, Chime.delta, ←s.leaves.mat,
    ←s.leaves.chord q.chord, bite_gc, Mor.pull_push, ker]

include s in
lemma superadd (ca : A.Clean) (q : Chime V) : q.delta A + q.delta H ≤ q.delta B := by
  rw [← s.rel]
  exact s.enters.delta_le ca q

lemma exact_term (ca : A.Clean) (ch : H.Clean)
    (e : ∀ {a} (t : PPTerm V a), wt (B.term t) = wt (A.term t) + wt (H.term t))
    {a} (t : PPTerm V a) :
    (s.f.app a).pull (B.term t) = A.term t ∧
    (s.g.app a).push (B.term t) = H.term t := by
  have e₀ := s.enters.pull_all ca (fun q => by
    rw [s.rel, q.delta_eq, q.delta_eq, q.delta_eq, e, e]
    linarith only) t
  refine ⟨e₀, (ch _).eq (s.leaves.sends.term t) ?_⟩
  have h := wt_ses (s.short a) (B.term t)
  rw [e, e₀] at h
  linarith only [h]

lemma rel_superadd (ca : A.Clean) {a b c : Page V C} (t : Bar a b c)
    {i : AT a.base A.base} {j : AT b.base B.base} {k : AT c.base H.base}
    (hi : a.Enters A i) (hj : b.Enters B j) (hk : c.Enters H k)
    (sf : ∀ d, i.app d ≫ₐ s.f.app d = t.f.app d ≫ₐ j.app d)
    (sg : ∀ d, j.app d ≫ₐ s.g.app d = t.g.app d ≫ₐ k.app d)
    (q : Chime V) :
    q.rel A (i.app _).range + q.rel H (k.app _).range ≤ q.rel B (j.app _).range := by
  have h₁ :
      A.term q.xy ⊔ (i.app _).range ≤ (s.f.app _).pull (B.term q.xy ⊔ (j.app _).range) := by
    rw [←Mor.push_le_iff, Mor.push_sup]
    apply sup_le_sup (s.enters.sends.term _)
    rw [← Mor.push_top, ← Mor.seq_push, sf, Mor.seq_push]
    exact Mor.push_le_range ..
  have h₂ :
      (s.g.app _).push (B.term q.xy ⊔ (j.app _).range) = H.term q.xy ⊔ (k.app _).range := by
    rw [q.sup, q.sup, Mor.push_sup, Mor.push_sup, s.leaves.chord q.chord, s.leaves.mat,
      ← Mor.push_top, ← Mor.seq_push, sg, Mor.seq_push, Mor.push_top,
      (t.leaves.epic _).range, Mor.push_top]
  rw [rel_eq, rel_eq, rel_eq, wt_ses (s.short _) (B.term q.xy ⊔ _), h₂,
    wt_add_range _ (A.term q.y), wt_add_range _ (B.term q.y), wt_add_range _ (H.term q.y),
    hi.chord q.chord, hj.chord q.chord, hk.chord q.chord]
  have htop : wt (⊤ : Sb (b.base q.dst)) = wt (⊤ : Sb (a.base q.dst)) + wt (⊤ : Sb (c.base q.dst)) :=
    t.wt_chord .top
  rw [htop, s.wt_chord q.chord, t.wt_chord q.chord]
  linarith only [(ca _).mono h₁]

end Bar

end Page

end OAI.NumberTheory.Langlands.GaloisReciprocity
