module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Ink
public import OAI.NumberTheory.Langlands.DiffLaw
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Idealized readings interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link Real
open scoped Ac Reg
open ProbabilityTheory MeasureTheory

variable {R : Arith} [Coherent R] [NeutralTensor R] {T : Press R}

def radius {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (F : Score L) := F.d2 0

def Mist {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (F : Score L) :=
  F.law = gaussianReal 0 (radius F ^ 2).toNNReal

structure RawInk (T : Press R) where
  w : ℝ
  pos : 0 < w
  f {A B : Type} {X} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    (p : Leaf T A X) (g : A → B) : Score X.Cut
  mist {A B X} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    (p : Leaf T A X) (g : A → B) : Mist (f p g)
  radius_le {A B X} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    (p : Leaf T A X) (g : A → B) : radius (f p g)^2 ≤ volumeRate w B
  radius_eq {A B X} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    (p : Leaf T A X) (g : A → B) : Fair g → radius (f p g)^2 = volumeRate w B
  free {A B X} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    (p : Leaf T A X) (g : A → B) : Free X.b (f p g)
  opp {A B X} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    (p : Leaf T A X) (g : A → B) : ∃ G, Free X.b G ∧ Mist G ∧ f p g + G = 0
  via {A B C X Y} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    [Finite C] [Nonempty C] (p : Leaf T A X) (q : Leaf T B Y) (g : A → C) (e : A ≃ B) :
    (p.go q e).iso.score (f p g) = f q (fun b => g (e.symm b))
  after {A B C X Y} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    [Finite C] [Nonempty C] (p : Leaf T A X) (q : Leaf T B Y) (g : A → C) :
    (f p g).tensor 0 = f (p ⊗ₚ q) (fun a => g a.1)
  tensor {A B C D X Y} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    [Finite C] [Nonempty C] [Finite D] [Nonempty D]
    (p : Leaf T A X) (q : Leaf T B Y) (g : A → C) (h : B → D) :
    Fair g → Fair h → (f p g).tensor (f q h) = f (p ⊗ₚ q) (Prod.map g h)
  diff {A B C X} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    [Finite C] [Nonempty C] (p : Leaf T A X) (g : A → B) (h : A → C) :
    (f p g).diffLaw (f p h) = gaussianReal 0 ((f p g).d2 (f p h) ^ 2).toNNReal
  bound {A B C X} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    [Finite C] [Nonempty C] (p : Leaf T A X) (g : A → B) (h : A → C) :
    Fair g → Fair h → (f p g).d2 (f p h) ≤ fuzz w g h
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
