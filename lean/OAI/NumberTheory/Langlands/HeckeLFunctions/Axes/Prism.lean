module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Anchor
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Probe
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Price.PriceAdd

/-!
# Splitting axis prices

Auxiliary data for constructing anchors and reducing detection to
mixed probes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

open Filter Topology CategoryTheory
open FundamentalCurve Forms Pairing
open scoped RealInnerProductSpace

attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k] {K : Kit k} {n : ℕ} (X : Axes K n)

/-- A grade under consideration. -/
structure Actor where
  R : CommAlgCat.{0} k
  act : R →ₐ[k] X.d.R
  rat x : X.s.rat (act x)
  good : Trop.ManyUnits k R
  tracks i : ∃ f, X.Tracks act i f

namespace Actor

variable {X} (a b : X.Actor)

abbrev price := X.price a.act

/-- Move-and-extend. -/
structure Over where
  f : a.R ⟶ b.R
  compat : ∃ p : X.P.Move, ∀ x, b.act (f x) = X.d.move p (a.act x)

def refl : a.Over a :=
  ⟨𝟙 _,1,fun _ => (X.d.move_one _).symm⟩

theorem track {R : CommAlgCat.{0} k} {ρ : R →ₐ[k] X.d.R}
    {i f} (hf : X.Tracks a.act i f) (e : a.R ⟶ R) (p : X.P.Move)
    (h : ∀ x, ρ (e x) = X.d.move p (a.act x)) :
    X.Tracks ρ i (f ≫ e) := by
  obtain ⟨q,hq⟩ := hf
  exact ⟨p*q, fun x => (h (f x)).trans (by rw [hq, X.d.move_mul])⟩

variable {a b}

theorem Over.track (e : a.Over b) {i f} (hf : X.Tracks a.act i f) :
    X.Tracks b.act i (f ≫ e.f) := by
  obtain ⟨_,h⟩ := e.compat
  exact a.track hf _ _ h

end Actor

variable [Points k]

/-- Price pieces and markings. -/
structure Prism where
  fee (a : X.Actor) : Fin n → Trop.Price k a.R
  mark (a : X.Actor) : Fin n → Phi a.R →+ K.H

namespace Prism

open Analysis.Langlands

variable {X} (P : X.Prism)

def gap (a : X.Actor) (i : Fin n) (p : Phi a.R) (v : K.H) : ℝ :=
  (P.fee a i).q p + ‖v‖ ^ 2 - 2 * ⟪P.mark a i p,v⟫

/-- Price on selected legs. -/
def part (a : X.Actor) (s : Finset (Fin n)) : Trop.Price k a.R :=
  ∑ i ∈ s, P.fee a i

structure Good (m : Metering K) : Prop where
  total (a : X.Actor) : P.part a Finset.univ = a.price
  comp {a b : X.Actor} (e : a.Over b) (i) :
    (P.fee b i).comap e.f.hom = P.fee a i
  le (a i p) : ‖P.mark a i p‖ ^ 2 ≤ (P.fee a i).q p
  approx (v : K.H) :
    ∃ x : ℕ → Phi (K.A (K.ord 1)),
      Tendsto (fun r => (m.marking _).put (x r)) atTop (𝓝 ((m.marking _).embed v))
  here {a : X.Actor} {i f} (hf : X.Tracks a.act i f) (x v) :
    P.gap a i (Phi.map f x) v =
      dist ((m.marking _).put x) ((m.marking _).embed v) ^ 2
  there {a : X.Actor} {i f} (hf : X.Tracks a.act i f) (x) {j} (hne : j ≠ i) :
    (P.fee a j).q (Phi.map f x) = 0

open Jet

/-- The remaining mixed criterion. -/
def Mix : Prop :=
  ∀ (a : X.Actor) (p : PairIdx n) {d} (z : Bool → Fin d → K.V n)
    (B : ℕ) (_ : 0 < B)
    (c : Dial) (u v : K.H)
    (_ : Enough B (fun s r => z s r p.i) u)
    (_ : Enough B (fun s r => z s r p.j) v) (ε : ℝ) (_ : 0 < ε),
  ∃ (b : X.Actor) (x : Bool → Fin d → Phi b.R),
    Nonempty (a.Over b) ∧
    (∀ σ r, ∑ i ∈ ({p.i,p.j} : Finset _), P.gap b i (x σ r) (z σ r i) ≤ ε ^ 2) ∧
    ∀ D, Phi.SquareLift (cash fun σ r => 2 • Square.sq ℚ (x σ r)) D →
      (cash fun σ r => reading c K.H.quat u v (z σ r p.i) (z σ r p.j)) ≤
        (B : ℝ) ^ 2 * P.part b {p.i,p.j} |D| + ε

theorem mix_one {X : Axes K 1} (P : X.Prism) : P.Mix := by
  intro a p
  exact False.elim (ne_of_lt p.lt (Subsingleton.elim ..))

end Prism

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes
