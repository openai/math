module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Awning.Up
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Snap

/-!
# Snapshot interpolation interface

Patch curve and surface snapshots through finitely many labels. Need
no surjectivity of restriction from a larger snapshot to a smaller.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Spindle Marker
open Matrix
open scoped Ac Space

set_option autoImplicit false

variable {n Λ : Type} [Fintype n]

variable {C : Ac.{0}} [Abel C]

namespace Survey

abbrev Curves (n : Type) (X : C) := (n → ℤ) → ℤ → P → Snap P X

open Awning

variable [Phases] [Division] [TorsionData] [Space C]

/-- External gauge, one label. Local snapshot conditions and
global conditions on words passing all snapshot tests. -/
structure Optic (T : Shifts Λ n) (l : Λ) {Y : C}
    (A : Curves n Y) (v : Slider n Y) : Prop where
  valid (p d u) : (A p d u).Valid
  fits : v.Fits (T l)
  deck {p d u f} : (A p d u).good f →
    ∀ s, ∀ {k}, Period k → f (s+k) = multiplier d u k s • f s
  shift {p d u f} : (A p d u).good f →
    ∀ a, (A p d (u+d*a)).good (fun s => f (s+a))
  period {p d u f} : (A p d u).good f →
    ∀ {k}, Period k → (A p d (u+k)).good (fun s => phase k s • f s)
  neg {p d u f} : (A p d u).good f → (A (-p) d (-u)).good (fun s => f (-s))
  mul {p d u f} : (A p d u).good f →
    ∀ a, (A p (d+1) (u+a)).good (fun s => thetaFn (s+a) • f s)
  slide {p d u f} : (A p d u).good f →
    ∀ a b, (A p d (u-twist (T l) 0 p (b-a))).good (fun s => v.path p a b s (f s))
  flat {d u g} : g ∈ code d u →
    ∀ x, (A 0 d u).good (fun s => g s • x)

variable [Fintype Λ] [Measured C] {X : Λ → C}

/-- Across all labels, rank of projection of a curve snapshot
to marked coordinates. -/
def roi {I : Type} {J : Λ → Type} [Fintype I] [∀ l, Fintype (J l)]
    (S : ∀ l, Snap P (X l)) (e : I → P) (m : ∀ l, J l → I) : ℝ :=
  ∑ l, (len C).rk ((Col.copies _ _).lift fun j => (S l).val e (m l j))

def cost {σ : Type} (S : ∀ l, Snap σ (X l)) {I : Type} [Fintype I] (e : I → σ) : ℝ :=
  ∑ l, rk ((S l).cut e)

/-- Across labels, need total rank monotone and a single snapshot
of sufficient rank. And each line projects into curve snapshots. -/
structure High (A : ∀ l, Curves n (X l)) (L : Rows₂ n) (B : W₂)
    (S : ∀ l, Snap Square (X l)) : Prop where
  valid (l) : (S l).Valid
  growth {I J : Type} [Fintype I] [Fintype J] {e : I → Square} {f : J → Square} :
    Set.range e ⊆ Set.range f → cost S e ≤ cost S f
  peak : ∃ (I : Type) (_ : Fintype I) (e : I → Square),
    (B.det : ℝ) * (∑ l, len C (X l)) ≤ cost S e
  line (l) (p) (hp : p ≠ 0) (a) {I : Type} [Fintype I] {e : I → P} {y} :
    (S l).vote (along p a ∘ e) y →
    (A l (L *ᵥ p) (deg B p) (twist B 0 p a)).vote e y

structure Valid (T : Shifts Λ n) (A : ∀ l, Curves n (X l)) (v : ∀ l, Slider n (X l)) :
    Prop where
  optic l : Optic T l (A l) (v l)
  symm l : (T l).IsSymm
  mean p : ∑ l, (deg (T l) p : ℝ) * len C (X l) = 0
  moment {L B} (h : Suitable T L B) :
    ∑ l, ((shifted T L B l).det : ℝ) * len C (X l) =
      (B.det : ℝ) * ∑ l, len C (X l)
  cap p {d : ℤ} (hd : 0 < d) u {I : Type} [Fintype I] (e : I → P) :
    cost (fun l => A l p d u) e ≤ d * ∑ l, len C (X l)
  fill {p d} (hp : p ≠ 0) (hd : Up T p d) u {I : Type} {J : Λ → Type}
      [Fintype I] [∀ l, Fintype (J l)] (hj : ∀ l, Fintype.card (J l) = (d + deg (T l) p : ℤ))
      (e : I → P) (m : ∀ l, J l → I) (hi : ∀ l, Function.Injective (red ∘ e ∘ m l)) :
    d * (∑ l, len C (X l)) ≤ roi (fun l => A l p d u) e m
  high {L B} (h : Suitable T L B) : ∃ S, High A L B S

structure Shows (T : Shifts Λ n) (l : Λ) {Y : C}
    (A : Curves n Y) (v : Slider n Y) (b : Bundle n Y) : Prop where
  bundle : b.Valid
  rate : b.T = T l
  gauge : b.V = v 0
  zero (s) : b.F 0 s = 0
  scan {J : Type} [Fintype J] (q : Hull.Query n J) :
    q.Good 0 → (∀ k, q.Good (T k)) →
    b.scanner J q = (A q.p q.degree q.u).cut q.pt
  recover {p d} (hp : p ≠ 0) (hd : Up T p d) (y : P → El Y) :
    (∀ s, y s = orbit b p s (y 0)) ↔
      ∀ u, ∀ g ∈ code (d+deg (T l) p-1) u,
        (A p d u).good (fun s => g s • y s)

end Survey

class SurveyLaw [Phases] [Division] [TorsionData] : Prop where
  resolve {n Λ : Type} [Fintype n] [Fintype Λ]
    {C : Ac.{0}} [Abel C] [Space C] [Measured C] {X : Λ → C}
    {T : Shifts Λ n} {A : ∀ l, Survey.Curves n (X l)} {v : ∀ l, Slider n (X l)}
    (h : Survey.Valid T A v) (l : Λ) :
    ∃ b, Survey.Shows T l (A l) (v l) b

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
