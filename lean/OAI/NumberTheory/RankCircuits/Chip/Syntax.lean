module

public import OAI.NumberTheory.RankCircuits.Spectrum.Test
public import Mathlib.Algebra.MvPolynomial.Variables
public import OAI.NumberTheory.RankCircuits.Chip.Book

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Chip

open Set
open scoped RealInnerProductSpace

variable {X Y : Type}


/-- Shape of a split: new variable on B; remaining signal at `lo`. -/
@[ext] structure Split (X : Type) where
  B : Book X
  lo : Pair X
  strict : lo.score < B.row.score

def Split.map (f : X → Y) (s : Split X) : Split Y :=
  ⟨s.B.map f, s.lo.map f, s.strict⟩

variable {S : Scene} {K R α β L : Type} [Field K] [Field L]

abbrev Signal (R L α : Type) [Field L] := MvPolynomial R (α → L)

def ofFun (f : α → L) : Signal R L α :=
  MvPolynomial.C f

def variableAt (r : R) : Signal R L α :=
  MvPolynomial.X r

def vars (z : Signal R L α) : Set R :=
  z.vars

/-- Additional syntax. Pairs and shapes may depend on an outer
steepness parameter n. -/
inductive Extra (S : Scene) (R L α : Type) [Field L] where
| tap (z : Signal R L α) (p : ℕ → Pair S.Site)
| split (r : R) (z : Signal R L α) (s : ℕ → Split S.Site)

def Extra.vars : Extra S R L α → Set R
| .tap z _ => Chip.vars z
| .split r z _ => insert r (Chip.vars z)

def signalPull (f : β → α) : Signal R L α →+* Signal R L β :=
  MvPolynomial.map (RingHom.pi (fun b => Pi.evalRingHom _ (f b)))

def Extra.pull (f : β → α) : Extra S R L α → Extra S R L β
| .tap z p => .tap (signalPull f z) p
| .split r z s => .split r (signalPull f z) s

abbrev Extras (S : Scene) (R L α : Type) [Field L] := Multiset (Extra S R L α)

def used (t : Extras S R L α) : Set R := ⋃ e ∈ t, e.vars

/-- A tap available from this Extra at the n-th level. -/
def Extra.Has (n : ℕ) (z : Signal R L α) (p : Pair S.Site) :
    Extra S R L α → Prop
| .tap w q => z = w ∧ p.Fits (q n)
| .split r w s =>
    (z = variableAt r ∧ ∃ q ∈ (s n).B.pairs, p.Fits q) ∨
    (z = w - variableAt r ∧ p.Fits (s n).lo)

def Has (t : Extras S R L α) (n : ℕ) (z : Signal R L α) (p : Pair S.Site) : Prop :=
  ∃ e ∈ t, e.Has n z p

def HasBook (t : Extras S R L α) (n : ℕ) (z : Signal R L α) (A : Book S.Site) : Prop :=
  ∀ p ∈ A.pairs, Has t n z p

/-- Moving core taps. -/
inductive Mix (u : ℝ) : Extras S R L α → Extras S R L α → Extras S R L α → Prop where
  | refl (x) : Mix u x x x
  | add {x y z x' y' z'} : Mix u x y z → Mix u x' y' z' →
      Mix u (x+x') (y+y') (z+z')
  | tap {z x y a b} :
      Mix u {.tap z (fun _ => ⟨S.core x,a⟩)}
            {.tap z (fun _ => ⟨S.core y,b⟩)}
            {.tap z (fun _ => ⟨S.core ((1-u)*x+u*y),(1-u)*a+u*b⟩)}

section Sensor

variable {m : Sensor K α}

def minus (S : Scene) (m : Sensor K α) : Pair S.Site :=
  ⟨S.core m.minus, m.band.b*m.size⟩

def plus (S : Scene) (m : Sensor K α) : Pair S.Site :=
  ⟨S.core m.plus, -(m.band.a*m.size)⟩

def sensorSplit (S : Scene) (hm : 0 < m.size) : Split S.Site where
  B := .single (minus S m)
  lo := plus S m
  strict := lt_trans (neg_lt_zero.mpr (mul_pos m.band.pos hm)) (mul_pos m.band.pos' hm)

def reading (v : K →+* L) (m : Sensor K α) : Signal R L α :=
  ofFun fun a => v (m.read a)

end Sensor

end OAI.NumberTheory.RankCircuits.Chip
