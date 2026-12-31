module

public import OAI.ArithmeticGeometry.Langlands.Slot
public import OAI.NumberTheory.Langlands.Price.RankDef

/-!
# Sweep interfaces

High-level interface for performing a sweep (P4 pins:sweep and P5
vertical). Start with a preparation, then attach in descending
degrees. Use a fresh `label` for *each*, indexed by decreasing
naturals; e.g. run down from index 27:
* preparation with 27,
* first attachment with 26,
* ... .

We follow the **residual** through these operations. (We do not need
to keep a global cochain complex.) An attachment takes it through a
prescribed transfer and then forms the cone of an incoming cell map.
State before index n has gap index n+1.

* `OnTrack`: numerical residual bounds upon reaching a gap; small mass
  in low phases, i.e. through the indicated cutoff, and at this point
  we can afford the next step.
* `Launch`: preparation gets us on track. In addition to residues
  we may of course track the μ values of the input through the sweep.
* `Advance`: one attachment gets us on track for the following step.

A `Port` is an abstract affordability predicate for one station on the
route. Later we construct these in terms of gate tests.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot

/-- Fix a bound on probe dimensions, and pick a large enough jump.
It is allowed to use instead an upper bound on dimensions and
angle losses as in `Slot.Boxes`. -/
structure Grid where
  d : ℕ
  h : ℕ
  large : 1048576 * (d + 1) ≤ h

/-- Label used for one edge transfer; `n` decreases during sweep. -/
def Grid.label (G : Grid) (n : ℕ) : ℚ := -((2 * (n : ℚ) + 1) * G.h)

/-- A gap price sits half-way between labels. -/
def Grid.gap (G : Grid) : ℕ → ℍ
  | 0 => I
  | n + 1 => ⟨⟨2 * ((n : ℝ) + 1) * G.h, 1⟩, Real.zero_lt_one⟩

/-- Sweep starts attaching at this degree. -/
def Grid.start (G : Grid) : ℤ := G.d + 3

/-- Target bound in the low tail for next degree k. -/
def cutoff (k : ℤ) : ℝ := -(k : ℝ) - 1 / 1024

/-- An affordability predicate at a slot. Arguments:
gap index, error bound, mass-work bound, object (residual). -/
structure Port (X : RatSlot) where
  covers : ℕ → ℝ → ℝ → X.Act → Prop
  iso {n e h A B} : covers n e h A → (A ≅ B) → covers n e h B
  mono {n e h A} : covers n e h A → ∀ {e' h'}, e ≤ e' → h ≤ h' → covers n e' h' A

variable {X Y : RatSlot}

/-- On track before attaching in degree k; mass-work and error have
to be tracked separately. Large costs **may not** multiply the error. -/
structure OnTrack (G : Grid) (P : Port X) (n : ℕ) (k : ℤ) (e h : ℝ) (A : X.Act) : Prop where
  e_nonneg : 0 ≤ e
  h_nonneg : 0 ≤ h
  covers : P.covers n e h A
  mass_le : (X.P I).mass A ≤ h
  tail : (X.P I).mass ((X.P I).lower (cutoff k) A) ≤ e
  gap_tail : (X.P (G.gap n)).mass ((X.P (G.gap n)).lower (cutoff k) A) ≤ e

lemma OnTrack.mono {G : Grid} {P : Port X} {n : ℕ} {k : ℤ} {e h : ℝ} {A : X.Act}
    (t : OnTrack G P n k e h A) {e' h' : ℝ} (he : e ≤ e') (hh : h ≤ h') :
    OnTrack G P n k e' h' A where
  e_nonneg := t.e_nonneg.trans he
  h_nonneg := t.h_nonneg.trans hh
  covers := P.mono t.covers he hh
  mass_le := t.mass_le.trans hh
  tail := t.tail.trans he
  gap_tail := t.gap_tail.trans he

/-- Preparation guarantee. We allow an initial error test at a floor
not too close to the input phases. Typically `err` is cokernel rank
there for the T-arrow. -/
def Launch (G : Grid) (n : ℕ) (P : Port Y) (C D : ℝ)
    (S : X.Act ⥤ Y.Act) (err : ℝ → X.Act → ℝ) : Prop :=
  ∀ (A : X.Act) {p : ℝ}, |p| ≤ 3 / 5 →
  (X.P I).Icc (p - 1/16) (p + 1/16) A →
  ∀ {f : ℝ}, p - 21 / 25 ≤ f → f ≤ p - 4 / 25 →
  OnTrack G P n G.start (C * err f A) (D * (X.P I).mass A) (S.obj A)

/-- Cell coefficient criterion. Pure degree k source, hitting
degree k of the target; higher degree errors in that target do
not have to vanish. -/
structure Hits {W : TriCat.{0}} (Q : Price W) (k : ℤ)
    {M V : W} (q : M ⟶ V) : Prop where
  pure : Q.Icc (-k) (-k) M
  epi : Q.rk (-k - 1/2) q = Q.r (-k - 1/2) V

/-- Step guarantee with input requirement `η`. It should be taken
small after bounds up through the preceding step are known.
C must not depend on aperture (it can depend on G, n). D can be huge.
A cell is given by any map of coefficients hitting degree k; by a
fresh display we mean passing to another slot *before* the step, not
part of this guarantee.
-/
def Advance (G : Grid) (n : ℕ) (P : Port X) (P' : Port Y)
    (C D η : ℝ)
    {S : X.Act ⥤ Y.Act} {L : X.Coef ⥤ Y.Act}
    (β : (X.Γ (G.label n) ⋙ L) ⟶ S) : Prop :=
  ∀ {k e h A}, OnTrack G P (n+1) k e h A →
    ∀ {M : X.Coef} (q : M ⟶ (X.Γ (G.label n)).obj A), Hits X.Q k q →
    ∀ {B : Y.Act} {b : S.obj A ⟶ B}, Y.Act.tri (L.map q ≫ β.app A) b →
      OnTrack G P' n (k-1) (C * (e + η * h)) (D * (h + X.Q.mass M)) B

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
