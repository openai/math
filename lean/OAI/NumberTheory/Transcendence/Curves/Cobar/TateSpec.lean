module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.Line
public import OAI.NumberTheory.Transcendence.Curves.Cobar.API
public import OAI.NumberTheory.Transcendence.Curves.Scheme.Smooth
public import OAI.NumberTheory.Transcendence.Geo.An.SolAff
public import OAI.NumberTheory.Transcendence.Geo.Point.RatPt
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Line
public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Sys
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameRule

/-!
# Path motive of a punctured line

Explicit smooth Cell; target realization property, parametric in the
choice of archimedean realization rule.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry SFT

namespace OAI.NumberTheory.Transcendence.Curves

open MixedTate MumfordTate Groups

variable {k α : Type} [Field k] [Finite α]

/-- Punctured line as smooth scheme. -/
def poleSm (p : α ↪ k) : SmFT k where
  toSFT := aff k (poleLine p).R
  smooth := SmoothCurve.smooth_aff ..

def poleSol (p : α ↪ k) (x : k) (hx : ∀ i, x ≠ p i) :
    Sol (.id k) (poleLine p).R :=
  polePt p (.id k) x (fun i => (sub_ne_zero.mpr (hx i)).isUnit)

def poleSec (p : α ↪ k) (x : k) (hx : ∀ i, x ≠ p i) :
    𝟙_ (SmFT k) ⟶ poleSm p :=
  ⟨sectionEquiv _ (poleSol p x hx).affPt⟩

def poleAt (p : α ↪ k) (x : k) (hx : ∀ i, x ≠ p i)
    (s : k →+* ℂ) : poleDomain (poleMap p s) :=
  ⟨s x, (mem_poleDomain ..).mpr fun i => s.injective.ne (hx i)⟩

def PathTateRealization (R : FrameRule qbar HT) : Prop :=
  ∀ {k α : Type} [Field k] [Finite α] [DecidableEq α], Nonempty (k →+* ℂ) →
    ∀ (p : α ↪ k) (x y : k) (hx : ∀ i, x ≠ p i) (hy : ∀ i, y ≠ p i) (n : ℕ),
      let X := (Cobar.path (poleSec p x hx) (poleSec p y hy) n).map (SmFT.forget k)
      ∃ d : Module.Basis (Word α n) k (X.HD 0),
        ∀ (s : k →+* ℂ) P,
          IsPathMatrix (poleMap p s) (poleAt p x hx s) (poleAt p y hy s) n P →
          ∃ r : X.Frames s 0 (Word α n), r.d = d ∧ (R.obj r).dual = P.toSys

end OAI.NumberTheory.Transcendence.Curves
