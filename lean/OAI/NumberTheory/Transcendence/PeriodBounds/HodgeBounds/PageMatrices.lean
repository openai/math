module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LoopSyntax
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Pages
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Double

/-!
# The matrices on the page

Layout for *Arithmetic estimates* H/K, at the finite level.

* `margin σ`: amplify a relabeling from arithmetic labels to Betti,
  acting on main (left).
* `render σ s`: two inputs, move to arithmetic labels,
  apply `double`.

Use `rowReg` for coherent Fintype and equality.
Thus when `l` = page length, `Beat` and `PageAutomorphism` are definitionally
matrices on (main page,external page) × mode (resp. × sector-mode).

Row axes `l` = number of sites; `d` = mode count.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
open Equiv Matrix

abbrev Row (l : ℕ) (X : Type) [Finite X] [Nonempty X] := rowReg id X l

variable (l d : ℕ) (X Y : Type) [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

abbrev Joint := Row l X × Row l Y
abbrev Single := Joint l X Y × Fin d
abbrev DoublePage := Joint l X Y × Bool × Fin d

abbrev Beat := Matrix (Single l d X Y) (Single l d X Y) ℂ
abbrev PageAutomorphism := GL (DoublePage l d X Y) ℂ

variable {l d X Y}

/-- A permutation amplified across sites. -/
def thump : Perm (X × Y) →* Perm (Single l d X Y) where
  toFun p := (AnnularComparison.pageBoth id p l).prodCongr (.refl _)
  map_one' := rfl
  map_mul' _ _ := rfl

def margin (σ : Perm X) : Perm (Single l d X Y) :=
  thump (σ.prodCongr (.refl _))

/-- Move a single-mode matrix from Betti coordinates to arithmetic. -/
def backbeat (σ : Perm X) : Beat l d X Y ≃+* Beat l d X Y :=
  reindexRingEquiv ℂ (margin σ).symm

lemma backbeat_apply (σ : Perm X) (A : Beat l d X Y) :
    backbeat σ A = A.submatrix (margin σ) (margin σ) :=
  rfl

lemma backbeat_one (A : Beat l d X Y) : backbeat 1 A = A :=
  rfl

/-- Render in arithmetic labels. -/
def render (σ : Perm X) (s : Bool → Beat l d X Y) : PageAutomorphism l d X Y :=
  CompositeHeights.double (backbeat σ (s false)) (backbeat σ (s true))

lemma render_one (s : Bool → Beat l d X Y) :
    render 1 s = CompositeHeights.double (s false) (s true) :=
  rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
