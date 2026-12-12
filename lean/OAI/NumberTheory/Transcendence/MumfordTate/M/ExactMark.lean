module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactLift
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactRibbon

/-!
# Rational cusp markings

To mark a reader over ℚ, at each finite level:
* consider the actual finite étale cover corresponding to the
  dual system modulo the level;
* the reader in anchor coordinates selects a sheet there;
* we give a point over ℚ((z)), **matching** the continuation of
  that sheet to the cusp (so specifying its germ), automatically
  invariant under conjugation over ℚ;
* these expansions converge over ℂ_p on the punctured unit disk.

This uses Laurent series with only finitely many negative powers;
analytic section on a punctured disk means given by convergent Laurent
series in affine coordinates. Here with a bounded global denominator.

Like the dR expansions, this is for each individual reader: in particular
the conjugation compatibility of Definition M.1. No comparison of
étale and dR families on the disk is implicit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Matrix Curves MeasureET ArithKit
open scoped LaurentSeries

variable {B : L.Base} {n : Type} [DecidableEq n] [Fintype n]

abbrev AnchorFiber (B : L.Base) (A : Cover B.line) :=
  Sol (point B).rv A

structure MarkCover (ρ : Γ B →* GL n ZHat) (m : ℕ) [NeZero m] where
  A : Cover B.line
  sheet : (n → ZMod m) ≃ AnchorFiber B A
  action (g : Γ B) (v) :
    g.trSol (sheet v) = sheet (v ᵥ* ((ρ g)⁻¹.val.map (ZHat.mod m)))

abbrev CuspPoint (B : L.Base) (A : Cover B.line) :=
  A →ₐ[B.line.R] ℚ⸨X⸩

variable [EtaleAnFacts]

/-- The cusp point gives the complex analytic germ. -/
def Matches (B : L.Base) {A : Cover B.line}
    (seed : AnchorFiber B A) (s : CuspPoint B A) : Prop :=
  ∀ a, ∃ d : ℝ, 0 < d ∧ ∀ x : B.plane, ‖(x : ℂ)‖ < d →
    ∀ p : Path B.anchor x, B.InCusp p →
      HasSum (fun l : ℤ => ((s a).coeff l : ℂ) * (x : ℂ) ^ l)
        ((walk B (.mk p)).trSol seed a : ℂ)

structure Extends (B : L.Base) {A : Cover B.line}
    (s : CuspPoint B A) : Prop where
  denom (a) : LaurentSeries.HasDenom (s a)
  padic (p : ℕ) [Fact p.Prime] (x : ℂ_[p]) (hx : x ≠ 0) (hx' : ‖x‖ < 1) :
    ∃ w : A.Fiber (algebraMap ℚ ℂ_[p]) x,
      ∀ a, HasSum (fun l : ℤ => ((s a).coeff l : ℂ_[p]) * x ^ l) (w.val a)

variable {ρ : Γ B →* GL n ZHat} {m : ℕ} [NeZero m]

abbrev MarkCover.Chosen (A : MarkCover ρ m)
    (v : n → ℤ) (s : CuspPoint B A.A) : Prop :=
  Matches B (A.sheet (fun j => (v j : ZMod m))) s

structure Marked (rho : Γ B →* GL n ZHat) (v : n → ℤ) : Prop where
  cover (k : ℕ) [NeZero k] : Nonempty (MarkCover rho k)
  chosen (k : ℕ) [NeZero k] (A : MarkCover rho k) : ∃! s, A.Chosen v s
  extends_disk {k : ℕ} [NeZero k] (A : MarkCover rho k) {s} :
    A.Chosen v s → Extends B s
  compatible {k j : ℕ} [NeZero k] [NeZero j] (h : k ∣ j)
    (A : MarkCover rho k) (D : MarkCover rho j) :
    ∃ f : A.A →ₐ[B.line.R] D.A,
      (∀ w, (D.sheet w).comp f = A.sheet ((ZMod.castHom h (ZMod k)) ∘ w)) ∧
      ∀ s t, A.Chosen v s → D.Chosen v t → t.comp f = s

open Filter in
/-- Simultaneous integrality outside finitely many primes and disk
assertions. -/
structure Ribbon.Disk {F I : Type} [DecidableEq F] [Fintype F]
    (R : Ribbon B n F I) (D : Lift B (F ⊕ n)) : Prop where
  ordinary (p : ℕ) [Fact p.Prime] (x : ℂ_[p]) (hx : x ≠ 0) (hx' : ‖x‖ < 1) :
    Polynomial.aeval x B.line.d ≠ 0
  dr :
    ∃ rd wd : I → (F ⊕ n) → PowerSeries ℚ,
      (∀ i, Taylor (R.reader i) (rd i) ∧ Taylor (R.writer i) (wd i)) ∧
      (∀ᶠ p : Nat.Primes in cofinite,
        ∀ i j k, ‖((PowerSeries.coeff k (rd i j) : ℚ) : ℚ_[p.val])‖ ≤ 1 ∧
          ‖((PowerSeries.coeff k (wd i j) : ℚ) : ℚ_[p.val])‖ ≤ 1) ∧
      ∀ (p : ℕ) [Fact p.Prime] (x : ℂ_[p]), ‖x‖ < 1 →
        ∀ i j, Summable (fun k => ((PowerSeries.coeff k (rd i j) : ℚ) : ℂ_[p]) * x ^ k) ∧
          Summable (fun k => ((PowerSeries.coeff k (wd i j) : ℚ) : ℂ_[p]) * x ^ k)
  et (i) : Marked D.rho (R.read i)

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
