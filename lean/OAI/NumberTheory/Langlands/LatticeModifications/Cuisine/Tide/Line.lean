module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Level
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Geo
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Rule

/-!
# Era matcher seam for Tide.Solver (not the solver API)

* Span low cut through aligned ridge flights on both sides (after moving
  the base buoy by battery isomorphism).
* Transfer renewal.
* Sample step.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

open Stereo

section

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}


/-- A witness at a given valid buoy:
move on the source by invertible tapes, same year widths.
Find a direct target Spot carrying the same cuts.
The matcher need not compare banks nor pick any canonical spot. -/
def Baulk (B : Bight x y) (wide : Qty → Prop) (r : Recipe x.U x.v.lamp Z)
    (r' : Recipe y.U y.v.lamp Z) :=
  ∀ (t : Buoy I K), t.Valid x → wide t.fare → ∀ {c}, Afloat x t c →
    ∃ a b i, Ship x t.fare a (fun i => (t.bag i).width) t.mark c ∧
      (∃ (f : Tape x.M (t.batch x) a) (g : Tape x.M a (t.batch x))
        (j : IsoA (meal x.U x.v.lamp (t.batch x)) (meal x.U x.v.lamp a)),
        mealMap x.U x.v.lamp f = j.hom ∧ mealMap x.U x.v.lamp g = j.inv) ∧
      B.spots a b i ∧ ∀ z, Paints B.L B.R i (r.k t.fare a z) (r'.k t.fare b z)

end

variable [Serre.Available.{0}]

section
variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {S : Theme I} {x : Years K S}
variable {U : UFrame I}

abbrev RidgeRel {t : Twin} {Z : Type}
    (σ τ : Strait t) (m : S.Records) (r : Recipe U (x.lamp m) Z) :=
  Ridge.Rule (m.station U t.face) (x.viewer m) σ.Wide τ.Wide
    (fun w {_} φ => (dry (m.station U t.face) (x.viewer m)).Works w 0 φ) r

variable {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
variable {m : S.Records} {n : T.Records}

def Hauls (t u : Twin) (B : Bight (x.harbor U t.face m) (y.harbor V u.face n)) :=
  ∀ {Z : Type} [GeneralizedBooleanAlgebra Z] {σ τ : Strait t} {σ' τ' : Strait u}
      {r : Recipe U (x.lamp m) Z} {r' : Recipe V (y.lamp n) Z},
    σ.Zone τ → σ'.Zone τ' →
    (∀ w, σ.Wide w → σ'.Wide w) → (∀ w, τ.Wide w → τ'.Wide w) →
    RidgeRel σ τ m r → RidgeRel σ' τ' n r' →
    B.Pass τ.Wide r r' → Baulk B σ.Wide r r'

def Lends (t : Twin) (B : Bight (x.harbor U t.face m) (y.harbor V t.face n)) :=
  ∀ {Z : Type} [GeneralizedBooleanAlgebra Z] {σ : Strait t}
      {r : Recipe U (x.lamp m) Z} {r' : Recipe V (y.lamp n) Z},
    σ.Sound →
    Live (m.station U t.face) r σ.Wide →
    Switching (m.station U t.face) t r σ.Wide →
    Live (n.station V t.face) r' σ.Wide →
    Switching (n.station V t.face) t r' σ.Wide →
    B.Pass σ.Wide r r' →
    (Kept σ m r ↔ Kept σ n r')

def ULends {F : Face} (B : Bight (x.harbor U F m) (y.harbor V F n)) :=
  ∀ {Z : Type} [GeneralizedBooleanAlgebra Z] {σ : Bay F}
      {r : Recipe U (x.lamp m) Z} {r' : Recipe V (y.lamp n) Z},
    σ.Sound → UHot σ m r → UHot σ n r' → B.Pass σ.Wide r r' →
      (UKept σ m r ↔ UKept σ n r')

end

class Line : Prop where
  pack {K : Ac.{0}} [Tensor K]
      {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
      {p : x.Buttons} {s : ℕ → ℕ} {t : Twin} {m : S.Records}
      {Z : Type} [GeneralizedBooleanAlgebra Z] {σ τ : Strait t} {r : Recipe U (x.lamp m) Z} :
    Ready U p s t m → σ.Zone τ → Level σ m r →
    RidgeRel σ τ m r
  expand {K : Ac.{0}} [Tensor K]
      {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
      {p : x.Buttons} {s : ℕ → ℕ} {t : Twin} {m : S.Records}
      {Z : Type} [GeneralizedBooleanAlgebra Z] {σ τ : Strait t} {r : Recipe U (x.lamp m) Z} :
    Ready U p s t m → σ.Zone τ → Hot τ m r → Kept τ m r →
    ∃ l, Meets (m.station U t.face) τ.Wide r l ∧
      Ridge.Sends (m.station U t.face) σ.Wide l ∧
      Switching (m.station U t.face) t l σ.Wide ∧
      RidgeRel σ τ m l
  lens {K : Ac.{0}} [Tensor K]
      {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
      {p : x.Buttons} {s : ℕ → ℕ} {t : Twin} {m : S.Records}
      {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
      {q : y.Buttons} {n : T.Records} {b : U.Branch V} {k : Calendar x b y} :
    Ready U p s t m → Ready V q s t n →
    k.Match m n → Mirrors k p q → ∀ h : (k.harbor t.face m n).Plugged,
      Hauls t t (Bight.lens h) ∧ Lends t (Bight.lens h)
  ulens {K : Ac.{0}} [Tensor K]
      {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
      {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : S.Records}
      {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
      {q : y.Buttons} {n : T.Records} {b : U.Branch V} {k : Calendar x b y} :
    Primed U p s F m → Primed V q s F n →
    k.Match m n → Mirrors k p q → ∀ h : (k.harbor F m n).Plugged,
      ULends (Bight.lens h)
  rise {K : Ac.{0}} [Tensor K]
      {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
      {p : x.Buttons} {s : ℕ → ℕ} {t : Twin} {m : S.Records}
      {u : Twin} {n : S.Records} :
    Ready U p s t m → Ready U p s u n →
    Rise U t.face m u.face n →
    Hauls t u (Bight.rise x U t.face m u.face n)
  lend_rise {K : Ac.{0}} [Tensor K]
      {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
      {p : x.Buttons} {s : ℕ → ℕ} {t : Twin} {m : S.Records} {n : S.Records} :
    Ready U p s t m → Ready U p s t n →
    Rise U t.face m t.face n →
    Lends t (Bight.rise x U t.face m t.face n)
  urise {K : Ac.{0}} [Tensor K]
      {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
      {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : S.Records} {n : S.Records} :
    Primed U p s F m → Primed U p s F n →
    Rise U F m F n →
    ULends (Bight.rise x U F m F n)
  sample : LowSample

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
