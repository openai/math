module
public import OAI.NumberTheory.RankCircuits.LT.Match.Key
public import OAI.NumberTheory.RankCircuits.LT.Match.Desk
public import OAI.NumberTheory.RankCircuits.LT.Match.Cap
public import OAI.NumberTheory.RankCircuits.LT.Match.Spectrum
public import OAI.NumberTheory.RankCircuits.LT.Arch.Hall
public import OAI.NumberTheory.RankCircuits.LT.Base.Good

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes}

inductive Chan (E : Type) [Field E] [NumberField E] (S : Set Nat.Primes)
  | sky (v : Spot E none) (h : Knob)
  | land (j : Key E S)

structure Score (E : Type) [Field E] [NumberField E] (S : Set Nat.Primes) where
  freq : Key E S → ℂ
  plain : Key E S → Prop
  esc : Key E S
  dark : ¬ plain esc

def diff (j : Key E S) : Shape :=
  .diff (j.v.size : ℂ)⁻¹ (by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast j.v.one_lt_size))

namespace Score

variable (m : Score E S)

def shape : Chan E S → Shape
  | .sky .. => .plain
  | .land j => if m.plain j then .plain else diff j

def target : Chan E S → ℂ
  | .sky .. => 1
  | .land j => m.freq j

abbrev out : Chan E S := .land m.esc

lemma shape_out : m.shape m.out = diff m.esc := ite_eq_right m.dark

lemma pos {j : Key E S} (hj : ¬ m.plain j) {n : ℕ}
    (h : (m.shape (.land j)).valid n) : 0 < n := by
  rw [shape, ite_eq_right hj] at h
  exact h.resolve_left (by intro e; cases e)

def Valid (l : List (Chan E S × ℕ)) : Prop :=
  (m.out :: l.map Prod.fst).Nodup ∧ ∀ p ∈ l, (m.shape p.1).valid p.2

end Score

structure Side (m : Score E S) (K : Type) [Field K] [NumberField K] where
  dest : Key E S → Key K S
  arch : Spot E none → Spot K none
  arch_onto : Function.Surjective arch
  only {j} : dest j = dest m.esc → j = m.esc
  k : Key E S → ℕ
  kpos (j) : 0 < k j
  short {j} : m.plain j → k j = 1
  size (j : Key E S) : j.v.size = (dest j).v.size ^ k j
  σ : K →+* K
  stable : (dest m.esc).v.under σ = (dest m.esc).v
  s : ℝ
  pos : 0 < s
  H : Set (Ade K)ˣ
  C : Amp (Ade K)ˣ
  cap : Cap s H C
  reach (j) : (dest j).v.P ^ k j ∈ H
  W : Parcel K
  pad : Pad S W
  good (j : Key K S) : Good K j.p

namespace Side

variable {m : Score E S} (P : Side m K)

abbrev e := P.dest m.esc
abbrev spin := Ade.mapG P.σ

lemma apart {j} (h : j ≠ m.esc) : Disjoint ({(P.dest j).loc} : Set _) {P.e.loc} :=
  Key.sep (mt P.only h)

end Side

end OAI.NumberTheory.RankCircuits.LT.Match
