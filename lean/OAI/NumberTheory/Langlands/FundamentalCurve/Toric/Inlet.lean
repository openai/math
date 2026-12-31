module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ArcWall
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Ink
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.Law.HBLaw

/-!
# Inlets, shape, and halo
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith BS
open ArithmeticIntersections.Toric (DyadRoot)
open scoped Ac Reg

variable {R : Arith} [Compatible R] {H : Axes R} {k : ℕ} {J : Type} {X : Reg R}

/-- Combined availability at one resolution. -/
structure Inlet (H : Axes R) (k : ℕ) extends Reef R k where
  law {a} : 0 < a → (H a).Law
  arc : toReef.Good H
  mixer : Mixer p
  valid : mixer.Good

/-- Scale, cutoffs and tolerances. -/
structure Shoal where
  m : ℕ
  b : ℝ
  η : ℝ

def Shoal.jet (s : Shoal) (d : ℕ) (A e : ℝ) :=
  e*s.b + d*(A*Real.exp (-s.b))

/-- Depth sum ≤e, excess mean ≤c. -/
structure Shoal.Room (s : Shoal) (d : ℕ) (A e c : ℝ) : Prop where
  tall : 0 < s.m
  wide : 2*(s.m:ℝ) ≤ A
  deep : e ≤ A
  zoom : 0 ≤ s.b
  fine : s.m * Real.exp (-s.b) ≤ 1/1000
  ok : s.η ∈ Set.Icc (0:ℝ) 1
  total : s.η + (d:ℝ)*(2*s.m/A) + s.jet d A e ≤ c
  cheap : s.jet d A e ≤ 1

lemma Shoal.Room.warm {s : Shoal} {d A e c} (h : s.Room d A e c) : 0 < A := by
  have := h.tall
  exact lt_of_lt_of_le (by positivity) h.wide

namespace Inlet
variable (u : Inlet H k)

@[implicit_reducible] def dock {A : ℝ} (h : 0 < A) : Reg R :=
  ⟨(H A).E,(u.law h).neutral,h.trans_eq (u.law h).rank.symm⟩

end Inlet

/-- Close-position majorants as required by arc estimates. -/
structure Halo (s : Shoal) {ι : Type} (pos : J → ι → ℂ)
    (f : J → BS X) : Prop where
  cap (j) : (f j).Capped 1
  major (t : Set J) (near : ∀ j ∈ t, ∀ j' ∈ t, ∀ a, dist (pos j a) (pos j' a) ≤ 2000/s.m) :
    ∃ g : BS X, g.Capped 1 ∧ g.mean ≤ s.η ∧ ∀ j ∈ t, (f j).s ≤ g.s

/-- Envelope conclusion. -/
def Spill {A : Reg R} (y : BS (A ⊗ᵣ X)) (p : A.Cut) (f : BS X) :=
  ∀ t, p.tensor (f.s.ge t) ≤ y.s.ge t ∧
    (-1 ≤ t → Credit (A ⊗ᵣ X).b (-3) (p.tensor (f.s.ge t)))

/-- One packet. -/
def reset (H : Axes R) (A) (z : DyadRoot.grid k) (t : ℝ) :=
  (H A).pkt (.ofDyad z.1) t

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
