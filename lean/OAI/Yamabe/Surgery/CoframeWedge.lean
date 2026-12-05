module

public import OAI.Yamabe.Manifolds.Alternating.Forms
public import OAI.Yamabe.Manifolds.Gram.Forms
public import Mathlib.Analysis.Complex.Basic

namespace OAI

/-! # Wedge notation on real and complex forms in the AK recipes -/

@[expose] public section

noncomputable section

namespace Yamabe.Surgery

open Manifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}

def complexWedge (a : Alternating E ℂ m) (b : Alternating E ℂ n) : Alternating E ℂ (m+n) :=
  Alternating.wedge (ContinuousLinearMap.mul ℝ ℂ) a b

scoped infixl:70 " ⋏ᵣ " => Alternating.scalarWedge
scoped infixl:70 " ⋏ᵢ " => complexWedge

def rePart (e : Alternating E ℂ n) : Alternating E ℝ n := Alternating.map Complex.reCLM e

def imPart (e : Alternating E ℂ n) : Alternating E ℝ n := Alternating.map Complex.imCLM e

def complex (a : Alternating E ℝ n) : Alternating E ℂ n := Alternating.map Complex.ofRealCLM a

def conjPart (e : Alternating E ℂ n) : Alternating E ℂ n :=
    Alternating.map (Complex.conjCLE : ℂ →L[ℝ] ℂ) e

def complexPair (a b : Alternating E ℝ n) : Alternating E ℂ n :=
  complex a + Complex.I • complex b

def complexGram (e : Alternating E ℂ 1) : Gram E :=
  Gram.pull e.to1 (Gram.std ℂ)

def complexArea (e : Alternating E ℂ 1) : Alternating E ℝ 2 := rePart e ⋏ᵣ imPart e

def phaseOrbit {A B : Type*} [SMul ℂ A] [SMul ℂ B] (a : A) (b : B) : Set (A × B) :=
  {p | ∃ c : ℂ, ‖c‖=1 ∧ p=(c • a,c • b)}

end Yamabe.Surgery

end

end

end OAI
