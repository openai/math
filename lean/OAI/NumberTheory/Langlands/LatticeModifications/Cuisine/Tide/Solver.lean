module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Level
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Rise

/-!
# Era movement Solver law

Intended users:
* M3 (Choreo etc.): lens and rise of a *signed* recipe on low/high
  chambers. Low crossings with only available Ground endpoint hypotheses.
* Unary: back-propagate a hot live recipe at given widths.
* Sampling: for high crossing see Coast.

An operation `Feed` has two predicates: sail on inlays, cross on recipes.
Writing service predicates on a feed helps formulate laws uniformly for
lens and rise. Rules turning one cross/signed witness into another need no
specific fees; additionally there is a fee/volume ratio rule.

No analytic uniqueness assumptions (or conclusions) outside wide widths
or on recipe values evaluated off swells.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

open Stereo
variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type}

structure Feed (x : Lot K I) (y : Lot K J) (Z : Type) where
  sail : (Qty → Prop) → Inlay x Z → Inlay y Z → Prop
  cross : (Qty → Prop) → Recipe x.U x.v.lamp Z → Recipe y.U y.v.lamp Z → Prop

section

variable {x : Lot K I} {y : Lot K J}

def Feed.lens {b : x.U.Branch y.U} {P : Projector x y b} (h : P.Plugged)
    (Z : Type) : Feed x y Z :=
  ⟨Sails h,Cross h⟩

local notation "X" => x.hedge.st
local notation "Y" => y.hedge.st

variable [GeneralizedBooleanAlgebra Z]

/-- Valid buoys are swells. -/
def FloatsHere (x : Lot K I) :=
  ∀ t : Buoy I K, t.Valid x → ∃ c,
    Swell x.M x.hedge.st t.fare (t.batch x) (fun i => (t.bag i).width) t.mark c

structure Surface (f : Feed x y Z) : Prop where
  floats : FloatsHere x ∧ FloatsHere y
  ratio {W W' r r' d d' v v'} :
    f.cross W r r' →
    Recipe.Good X r W d → Recipe.Good Y r' W' d' →
    Worthy X x.v.lamp v → Worthy Y y.v.lamp v' →
    ∀ q, (X).F.White q → W q → W' q → ∀ z, d q z / v q = d' q z / v' q
  high {W r r' ink ink'} :
    Live X r W → Live Y r' W →
    Backs W ink r → Backs W ink' r' → f.sail W ink ink' →
    f.cross W r r'
  pull {W r' ink ink'} :
    Live Y r' W → Backs W ink' r' → f.sail W ink ink' →
    (∀ q, W q → (X).F.White q) →
    ∃ r, Live X r W ∧ Backs W ink r ∧ f.cross W r r' ∧
      (∀ t, Async Y t r' W → Async X t r W) ∧
      (UAsync Y r' W → UAsync X r W)

end

section
variable {S : Theme I} {x : Years K S} {U : UFrame I}

def Feed.rise (x : Years K S) (U : UFrame I)
    (F : Face) (m : S.Records) (G : Face) (n : S.Records) (Z : Type) :
    Feed (x.harbor U F m) (x.harbor U G n) Z :=
  ⟨RiseSails,RiseCross x F m n⟩

variable {T : Theme J} {y : Years K T} {V : UFrame J}
variable {m : S.Records} {n : T.Records}
variable [GeneralizedBooleanAlgebra Z]

structure SpanLow (t u : Twin)
    (f : Feed (x.harbor U t.face m) (y.harbor V u.face n) Z) : Prop extends Surface f where
  lower {σ τ : Strait t} {σ' τ' : Strait u} {r r'} :
    σ.Zone τ → σ'.Zone τ' →
    (∀ q, σ.Wide q → σ'.Wide q) → (∀ q, τ.Wide q → τ'.Wide q) →
    Level σ m r → Level σ' n r' →
    f.cross τ.Wide r r' →
    f.cross σ.Wide r r'

structure Deep (t : Twin)
    (f : Feed (x.harbor U t.face m) (y.harbor V t.face n) Z) : Prop
    extends SpanLow t t f where
  keep {σ : Strait t} {r r'} :
    σ.Sound →
    Live (m.station U t.face) r σ.Wide →
    Switching (m.station U t.face) t r σ.Wide →
    Live (n.station V t.face) r' σ.Wide →
    Switching (n.station V t.face) t r' σ.Wide →
    f.cross σ.Wide r r' →
    (Kept σ m r ↔ Kept σ n r')
  gain_on_source {σ τ : Strait t} {r r'} :
    σ.Zone τ → Hot τ m r → Active σ n r' → f.cross τ.Wide r r' →
    ∃ l, Active σ m l ∧ Meets (m.station U t.face) τ.Wide r l ∧
      f.cross σ.Wide l r'
  gain_on_target {σ τ : Strait t} {r r'} :
    σ.Zone τ → Active σ m r → Hot τ n r' → f.cross τ.Wide r r' →
    ∃ l, Active σ n l ∧ Meets (n.station V t.face) τ.Wide r' l ∧
      f.cross σ.Wide r l

structure UDeep {F : Face}
    (f : Feed (x.harbor U F m) (y.harbor V F n) Z) : Prop extends Surface f where
  keep {σ : Bay F} {r r'} :
    σ.Sound → UHot σ m r → UHot σ n r' → f.cross σ.Wide r r' →
    (UKept σ m r ↔ UKept σ n r')

end

/-- Surface laws are also available more generally with Coast alone. -/
class Solver : Prop where
  lens {K : Ac.{0}} [Tensor K]
      {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
      {p : x.Buttons} {s : ℕ → ℕ} {t : Twin} {m : S.Records}
      {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
      {q : y.Buttons} {n : T.Records} {b : U.Branch V} {k : Calendar x b y} :
    Ready U p s t m → Ready V q s t n →
    k.Match m n → Mirrors k p q →
    ∀ (h : (k.harbor t.face m n).Plugged) (Z : Type) [GeneralizedBooleanAlgebra Z],
      Deep t (Feed.lens h Z)
  ulens {K : Ac.{0}} [Tensor K]
      {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
      {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : S.Records}
      {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
      {q : y.Buttons} {n : T.Records} {b : U.Branch V} {k : Calendar x b y} :
    Primed U p s F m → Primed V q s F n →
    k.Match m n → Mirrors k p q →
    ∀ (h : (k.harbor F m n).Plugged) (Z : Type) [GeneralizedBooleanAlgebra Z],
      UDeep (Feed.lens h Z)
  rise {K : Ac.{0}} [Tensor K]
      {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
      {p : x.Buttons} {s : ℕ → ℕ} {t : Twin} {m : S.Records} {n : S.Records} :
    Ready U p s t m → Ready U p s t n →
    Rise U t.face m t.face n →
    ∀ (Z : Type) [GeneralizedBooleanAlgebra Z], Deep t (Feed.rise x U t.face m t.face n Z)
  urise {K : Ac.{0}} [Tensor K]
      {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
      {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : S.Records} {n : S.Records} :
    Primed U p s F m → Primed U p s F n →
    Rise U F m F n →
    ∀ (Z : Type) [GeneralizedBooleanAlgebra Z], UDeep (Feed.rise x U F m F n Z)
  enlarge {K : Ac.{0}} [Tensor K]
      {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
      {p : x.Buttons} {s : ℕ → ℕ} {t : Twin} {m : S.Records}
      {u : Twin} {n : S.Records} :
    Ready U p s t m → Ready U p s u n →
    Rise U t.face m u.face n →
    ∀ (Z : Type) [GeneralizedBooleanAlgebra Z],
      SpanLow t u (Feed.rise x U t.face m u.face n Z)
  sample_low : LowSample

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
