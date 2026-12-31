module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Slider
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Marker.MarkerSurface
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sample
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tape.Sampler

/-!
# Awning

Aerial post snapshots for finitely many shifts. This interface
doesn't know how the tapes got produced, or about snapshots.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Spindle Marker
open Matrix
open scoped Ac Space

set_option autoImplicit false

variable {n Λ : Type} [Fintype n] {T : Shifts Λ n}

namespace Awning

/-- External tape width in safe range. -/
def Up (T : Shifts Λ n) (p) (d : ℤ) :=
  0 < d ∧ ∀ l, 0 < d + deg (T l) p


variable [Phases] [Division] [TorsionData]
variable {C : Ac.{0}} [Abel C] [Space C] {X : Λ → C}

/-- Snapshot curve system for one label: external width. -/
structure Panel (T : Shifts Λ n) (l : Λ) {Y : C}
    (A : Curves n Y) (v : Slider n Y) : Prop where
  fits : v.Fits (T l)
  deck {p d u f} : Up T p d → f ∈ A p d u →
    ∀ s, ∀ {k}, Period k → f (s+k) = multiplier d u k s • f s
  shift {p d u f} : Up T p d → f ∈ A p d u →
    ∀ a, (fun s => f (s+a)) ∈ A p d (u+d*a)
  period {p d u f} : Up T p d → f ∈ A p d u →
    ∀ {k}, Period k → (fun s => phase k s • f s) ∈ A p d (u+k)
  neg {p d u f} : Up T p d → f ∈ A p d u →
    (fun s => f (-s)) ∈ A (-p) d (-u)
  mul {p d u f} : Up T p d → f ∈ A p d u →
    ∀ a, (fun s => thetaFn (s+a) • f s) ∈ A p (d+1) (u+a)
  slide {p d u f} : Up T p d → f ∈ A p d u →
    ∀ a b, (fun s => v.path p a b s (f s)) ∈ A p d (u-twist (T l) 0 p (b-a))
  blank {d u f} : 0 < d → f ∈ A 0 d u →
    ∀ g : El Y →ₗ[K0] K0, (fun s => g (f s)) ∈ code d u
  perfect {p d u} : p ≠ 0 → Up T p d →
    Perfect (A p d u) (d+deg (T l) p)

/-- Multi-panel snapshot system including the mass conditions
and compatibility with lines on surfaces. -/
structure Valid [Measured C] [Fintype Λ] (T : Shifts Λ n)
    (A : ∀ l, Curves n (X l)) (v : ∀ l, Slider n (X l)) : Prop where
  panel (l) : Panel T l (A l) (v l)
  symm (l) : (T l).IsSymm
  moment {L B} (h : Suitable T L B) :
    ∑ l, ((shifted T L B l).det : ℝ) * len C (X l) =
      (B.det : ℝ) * ∑ l, len C (X l)
  sky {L B} (h : Suitable T L B) :
    ∃ S : ∀ l, Tape Square (X l),
      (B.det : ℝ) * (∑ l, len C (X l)) ≤ (∑ l, (S l).mass) ∧
      ∀ l, ∀ f ∈ S l, ∀ p ≠ 0, ∀ a,
        (fun s => f (along p a s)) ∈ A l (L *ᵥ p) (deg B p) (twist B 0 p a)

def orbit {Y : C} (b : Bundle n Y) (p s) := b.F p s ≫ₐ b.V (along p 0 s)

structure Shows (T : Shifts Λ n) (l : Λ) {Y : C}
    (A : Curves n Y) (v : Slider n Y) (b : Bundle n Y) : Prop where
  bundle : b.Valid
  rate : b.T = T l
  gauge : b.V = v 0
  zero (s) : b.F 0 s = 0
  scan {J : Type} [Fintype J] (q : Hull.Query n J) :
    q.p ≠ 0 → Up T q.p q.degree →
    b.scanner J q = (A q.p q.degree q.u).sample (Col.copies J Y) q.pt
  recover {p d} (hp : p ≠ 0) (hd : Up T p d) (y : P → El Y) :
    (∀ s, y s = orbit b p s (y 0)) ↔
      ∀ u, ∀ g ∈ code (d+deg (T l) p-1) u,
        (fun s => g s • y s) ∈ A p d u

end Awning

class AwningLaw [Phases] [Division] [TorsionData] : Prop where
  resolve {n Λ : Type} [Fintype n] [Fintype Λ]
    {C : Ac.{0}} [Abel C] [Space C] [Measured C] {X : Λ → C}
    {T : Shifts Λ n} {A : ∀ l, Curves n (X l)} {v : ∀ l, Slider n (X l)}
    (h : Awning.Valid T A v) (l : Λ) :
    ∃ b, Awning.Shows T l (A l) (v l) b

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
