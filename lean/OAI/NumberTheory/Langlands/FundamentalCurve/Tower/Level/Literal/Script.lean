module

public import OAI.NumberTheory.Langlands.ED.Framed.TileShift
public import OAI.Analysis.Langlands.PSquare

/-!
# Scripts and dials
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open ED

variable {d : Type}

def rationalRow (x : d → ℚ) : d → GaussRat := fun i => x i

/-- A signed script lists positive and negative entries. -/
structure Script (R : Type) where
  plus : List R
  minus : List R

def repeatList {R : Type} (l : List R) (m : ℕ) : List R :=
  (List.replicate m l).flatten

namespace Script

open Analysis.Langlands

variable {R S : Type}

def repeats (f : Script R) (m : ℕ) : Script R :=
  ⟨repeatList f.plus m, repeatList f.minus m⟩

def neg (f : Script R) : Script R := ⟨f.minus,f.plus⟩

def map (f : Script R) (g : R → S) : Script S := ⟨f.plus.map g,f.minus.map g⟩

def total (f : Script R) [AddCommGroup S] (g : R → S) : S :=
  (f.plus.map g).sum - (f.minus.map g).sum

def tensor (f : Script R) [NormedAddCommGroup S] [NormedSpace ℝ S]
    (g : R → S) : PSquare ℝ S :=
  f.total (fun x => 2 • PSquare.sq ℝ (g x))

variable (f : Script (d → ℚ))

def width : Width d := f.total (fun x => twice (rationalRow x))

def jump {C : Type} [CommRing C] (r : Framed.Route d C) : Cˣ :=
  Framed.walk r 0 (f.plus.map rationalRow) /
    Framed.walk r f.width (f.minus.map rationalRow)

end Script

/-- Basis change from the fixed pair of Θ sections: first section
as in the first row, second as in second row. -/
structure Dial where
  a : K0
  b : K0
  c : K0
  d : K0
  det : a*d - b*c ≠ 0

section dial
variable [Division] [Fintype d]
variable {k : Type} [Field k] [Algebra K0 k] {C : Type} [CommRing C] [Algebra k C]
open Division

def Dial.rel (d₀ : Dial) (p : Framed k d C) (z : C) (r : Framed.Route d C) : Prop :=
  let j := (algebraMap k C).comp (algebraMap K0 k)
  ∀ W x, let s := p.eval (sqS W x); let t := p.eval (sqT W x)
    (r W x).val = j d₀.a * s + j d₀.b * t + (j d₀.c * s + j d₀.d * t) * z

end dial

variable {R S : Type}

@[simp] lemma repeatList_zero (l : List R) : repeatList l 0 = [] := rfl

lemma repeatList_succ (l : List R) (m : ℕ) :
    repeatList l (m+1) = l ++ repeatList l m := by
  simp only [repeatList, List.replicate_succ, List.flatten_cons]

lemma map_repeatList (g : R → S) (l : List R) (m : ℕ) :
    (repeatList l m).map g = repeatList (l.map g) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [repeatList_succ, repeatList_succ, List.map_append, ih]

lemma repeatList_add (l : List R) (m n : ℕ) :
    repeatList l (m+n) = repeatList l m ++ repeatList l n := by
  simp only [repeatList, List.replicate_add, List.flatten_append]

lemma repeatList_mul (l : List R) (m n : ℕ) :
    repeatList l (m*n) = repeatList (repeatList l m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [repeatList_succ, ← ih, ← repeatList_add, Nat.mul_succ, Nat.add_comm]

@[to_additive]
lemma prod_repeatList [Monoid R] (l : List R) (m : ℕ) :
    (repeatList l m).prod = l.prod ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [repeatList_succ, List.prod_append, ih, pow_succ']

namespace Script

lemma repeats_mul (f : Script R) (m n : ℕ) :
    f.repeats (m*n) = (f.repeats m).repeats n := by
  simp only [repeats, repeatList_mul]

lemma total_map {T : Type} [AddCommGroup S] (f : Script R) (g : R → T) (h : T → S) :
    (f.map g).total h = f.total (h ∘ g) := by simp [total, map]

lemma total_repeats [AddCommGroup S] (f : Script R) (m : ℕ) (g : R → S) :
    (f.repeats m).total g = m • f.total g := by
  simp only [repeats, total, map_repeatList, sum_repeatList, smul_sub]

lemma tensor_repeats [NormedAddCommGroup S] [NormedSpace ℝ S]
    (f : Script R) (m : ℕ) (g : R → S) :
    (f.repeats m).tensor g = m • f.tensor g :=
  total_repeats ..

variable (f : Script (d → ℚ))

lemma width_eq :
    f.width = advance (f.plus.map rationalRow) - advance (f.minus.map rationalRow) := by
  simp only [width, total, advance, List.map_map, Function.comp_def]

lemma meet :
    f.width + advance (f.minus.map rationalRow) = advance (f.plus.map rationalRow) := by
  rw [width_eq, sub_add_cancel]

lemma width_neg : f.neg.width = -f.width := by
  rw [width_eq, width_eq, neg_sub]; rfl

lemma width_repeats (m : ℕ) : (f.repeats m).width = m • f.width := total_repeats ..

end Script

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
