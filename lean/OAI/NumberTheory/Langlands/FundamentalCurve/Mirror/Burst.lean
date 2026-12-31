module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.CopyArrays

/-!
# Synchronous templates for word families

Used in the Mirror B-grid calibration. A Burst gives candidate pulse
schedules generating words. We impose conditions through tests
(categorically, not by infinite intersections on elements). Lift means
each generating pulse has a generating-word lift.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open scoped Ac

/-- Fixed number of pulses. -/
@[ext]
structure Burst (τ : Type*) {C : Ac} (X : C) (n : ℕ) where
  pulse (i : Fin n) (t : τ) : Mor X X

namespace Burst

variable {τ : Type*} {C D : Ac} {X Y Z : C} {n m : ℕ}

def map (b : Burst τ X n) (f : AF C D) : Burst τ (f X) n :=
  ⟨fun i t => f.map (b.pulse i t)⟩

def pull (b : Burst τ X n) (e : IsoA Y X) : Burst τ Y n :=
  ⟨fun i t => e.hom ≫ₐ b.pulse i t ≫ₐ e.inv⟩

def sum {I : Type*} [Finite I] {A : I → C} (b : ∀ i, Burst τ (A i) n) :
    Burst τ (bipro A) n :=
  ⟨fun j t => bipro.map (fun i => (b i).pulse j t)⟩

def eval (b : Burst τ X n) (t : τ) : Mor (copies (Fin n) X) X :=
  bipro.desc (fun i => b.pulse i t)

/-- Each post pulse admits an incidence lift, projecting onto a word in pre. -/
def Lifts (pre : Burst τ X n) (post : Burst τ Y m) (inc : Mor Z X)
    (read : Mor Z Y) : Prop :=
  ∀ j : Fin m, ∃ (c : Fin n → Mor Y X) (w : τ → Mor Y Z),
    ∀ t, w t ≫ₐ read = post.pulse j t ∧
         w t ≫ₐ inc = ∑ i, c i ≫ₐ pre.pulse i t

variable [Abel C]

/-- Finitely decodable. -/
def Reliable (b : Burst τ X n) : Prop :=
  ∃ d : Finset τ, ∀ x y, (∀ t ∈ d, b.eval t x = b.eval t y) → x = y

variable [Measured C] [LengthComplete C]

def tests (b : Burst τ X n) (U : Sb X) : Sb (copies (Fin n) X) :=
  ⨅ t, (b.eval t).pull U

/-- Capacity through `U`. -/
def cap (b : Burst τ X n) (U : Sb X) : ℝ :=
  rk (b.tests U)

end Burst
end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
