module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Flight

/-!
# Ridges: extending the cut via joint flights

A rule for computing low cuts at the *bottom* pedestal. The flight must
be authorized and fit; no marker change occurs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open PIT Supply Cube Filter
open scoped Ac

/-- Joint pullback of subobjects. -/
def screen {C : Ac} [Abel C] {A : Type*} [Finite A]
    {X : C} {Y : A → C} (f : (i : A) → Mor X (Y i)) (S : (i : A) → Sb (Y i)) : Sb X :=
  letI := Fintype.ofFinite A
  Finset.univ.inf (fun i => (f i).pull (S i))

abbrev Exit (n : ℕ) := {t : Vtx n // Edge ⊥ t}

variable {I : Type} {M : Machine I} {n : ℕ}

def egress (v : Viewer M) (φ : Flight M n) (a : Batch M.N) (e : Exit n) :
    Tape M (a.mul (φ.load ⊥)) (a.mul (φ.load e.1)) :=
  (φ.box v a).edge _ _ e.2

structure Fits (s : Station I) (φ : Flight M n) (m : I → Marker) (a : Batch M.N) : Prop where
  apart : apartFrom s a.use φ.all
  before : s.Before φ.all (fun i => (m i).word)

def IsSteps (U : UFrame I) (φ : Flight M n) := ∀ᶠ i in U.f, (φ.all i).Steps

def Soon (s : Station I) (φ : Flight M n) :=
  ∀ᶠ i in s.U.f, ∀ m : Marker, m.word ⊆ (s.K i).tokens → s.batch ≤ m.addr.batch →
    (s.K i).Before (φ.all i) m.word

abbrev Permit (M : Machine I) := Qty → {n : ℕ} → Flight M n → Prop

variable {Z : Type} [Serre.Available.{0}]

/-- Bottom cut is pulled back from the outgoing cuts. -/
def Rule (s : Station I) (v : Viewer M) (lo hi : Qty → Prop)
    (allow : Permit M) (r : Recipe s.U v.lamp Z) : Prop :=
  ∀ {x a y m c}, lo x → Swell M s x a y m c →
    ∀ {w n} {φ : Flight M n}, φ.Valid s w → allow w φ → hi (x+w) →
      Fits s φ m a → ∀ z,
        r.k x (a.mul (φ.load ⊥)) z =
          screen (fun e => mealMap s.U v.lamp (egress v φ a e))
                 (fun e => r.k (x+w) (a.mul (φ.load e.1)) z)

/-- Tape sends condition, separated from revenue. -/
def Sends (s : Station I) {p : Lamps M} (wide : Qty → Prop)
    (r : Recipe s.U p Z) : Prop :=
  ∀ {x a y m c x' a' y' m' c'}, wide x → Swell M s x a y m c →
    wide x' → Swell M s x' a' y' m' c' →
    x ≤ x' → (∀ᶠ i in s.U.f, y i ≤ y' i) → ∀ (f : Tape M a a') (z),
      (mealMap s.U p f).push (r.k x a z) ≤ r.k x' a' z

omit [Serre.Available.{0}] in
structure Issues (s : Station I) (hi : Qty → Prop) (allow : Permit M) : Prop where
  inhabited : s.F.Nonempty
  mono {x w} : hi x → s.F.supports w → 0 ≤ w → hi (x+w)
  flight (A : I → Tokens) : RoleSpare s.U A →
    ∃ w n, ∃ φ : Flight M n, φ.Valid s w ∧ allow w φ ∧ hi w ∧
      Soon s φ ∧ IsSteps s.U φ ∧ apartFrom s A φ.all

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
