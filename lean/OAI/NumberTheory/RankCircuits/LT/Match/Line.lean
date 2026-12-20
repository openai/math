module
public import OAI.NumberTheory.RankCircuits.LT.Match.Score
public import OAI.NumberTheory.RankCircuits.LT.Match.Note
public import OAI.NumberTheory.RankCircuits.LT.Finite.Within

/-! Performance and readings. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes}

@[ext]
structure Line (K : Type) [Field K] [NumberField K] (S : Set Nat.Primes) where
  center : (Ade K)ˣ →* ℂ
  tone : Key K S → ℂ
  knob : Spot K none → Knob → ℂ

structure Plays (f : GL2 (Ade K) → ℂ) (l : Line K S) : Prop where
  center (z) : Note f (point (GL2.scalar z)) (l.center z)
  sphere (j : Key K S) : Note f j.v.eK 1
  tone (j : Key K S) : Note f j.v.T (l.tone j)
  knob (v : Spot K none) (h : Knob) : Note f (h.ade v) (l.knob v h)

namespace Plays
variable {f : GL2 (Ade K) → ℂ} {l : Line K S}

lemma cont (h : Plays f l) : Continuous f := (h.center 1).cont

lemma unique {l' : Line K S} (a : Plays f l) (b : Plays f l') (hn : f ≠ 0) : l = l' :=
  Line.ext (DFunLike.ext _ _ fun z => (a.center z).unique (b.center z) hn)
    (funext fun j => (a.tone j).unique (b.tone j) hn)
    (funext fun v => funext fun h => (a.knob v h).unique (b.knob v h) hn)

lemma zed (a : Plays f l) (j : Key K S) :
    Note f j.v.Z (l.center j.v.P) := a.center _

lemma center_eq (a : Plays f l) (z) (g) :
    f (g * GL2.scalar z) = l.center z * f g := by
  rw [← point_act _ a.cont, (a.center z).eqn]; rfl

end Plays

namespace Side

variable {m : Score E S} (P : Side m K) {l : Line K S} {f : GL2 (Ade K) → ℂ}

def Root (l : Line K S) : Prop := ∀ z ∈ P.H, l.center z = 1

lemma core (a : Plays f l) (h : P.Root l) : Core P.H f := by
  intro z hz g
  rw [(GL2.scalar_commute g z).eq, a.center_eq, h z hz, one_mul]

lemma rooted (a : Plays f l) (hn : f ≠ 0) (h : Core P.H f) : P.Root l := by
  intro z hz
  refine (a.center z).unique (.played a.cont ?_) hn
  funext g
  rw [point_act _ a.cont, ← (GL2.scalar_commute g z).eq, h z hz]

def read (l : Line K S) : Chan E S → ℂ
  | .sky v h => l.knob (P.arch v) h
  | .land j => adams (P.k j) (l.tone (P.dest j)) (l.center (P.dest j).v.P)

def raw : Chan E S → Parcel K
  | .sky v h => h.ade (P.arch v)
  | .land j => adams (P.k j) (P.dest j).v.T (P.dest j).v.Z

lemma raw_note (a : Plays f l) (c) : Note f (P.raw c) (P.read l c) := by
  cases c with
  | sky v h => exact a.knob _ _
  | land j => exact (a.tone _).trace (a.zed _) _

structure Mark (l : Line K S) : Prop where
  root : P.Root l
  read : P.read l = m.target

variable {P}

lemma Root.pow (h : P.Root l) (j) :
    l.center (P.dest j).v.P ^ P.k j = 1 := by
  rw [← map_pow]
  exact h _ (P.reach j)

lemma Root.plain (h : P.Root l) {j} (hj : m.plain j) :
    l.center (P.dest j).v.P = 1 := by
  simpa only [P.short hj, pow_one] using h.pow j

lemma Mark.knob (h : P.Mark l) (v) (b) : l.knob v b = 1 := by
  obtain ⟨w,rfl⟩ := P.arch_onto v
  exact congrFun h.read (.sky w b)

lemma Mark.tone (h : P.Mark l) {j} (hj : m.plain j) : l.tone (P.dest j) = m.freq j := by
  simpa only [Side.read, P.short hj, adams_one, Score.target] using congrFun h.read (.land j)

end Side

end OAI.NumberTheory.RankCircuits.LT.Match
