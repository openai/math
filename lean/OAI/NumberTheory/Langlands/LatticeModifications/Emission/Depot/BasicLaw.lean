module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys

/-!
# Horizontal and shift laws of depots
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot

open Supply Travel _root_.CategoryTheory Filter Topology
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable (D : Depot K)
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}

structure BaseRules (U : UFrame I) (x : Years K S) (p : x.Buttons) (s : ℕ → ℕ) : Prop where
  bench {F m} : x.Grown U p s F m → (D.Venue U x F m).P.Bench (F.light s)
  incl {F m n r} : x.Incl U p s F m n r →
    (D.Venue U x F m).Passport (D.Venue U x F n) (.id _) r (D.incl U x F m n)
  enter {F G m} : D.Gate U x p s F G m →
    (D.Venue U x F m).Passport (D.Venue U x G m) (F.route G) 1 (D.enter U x F G m)
  incl_comp {F m n k a r} : x.Incl U p s F m n a → x.Incl U p s F n k r →
    D.incl U x F m n ≫ D.incl U x F n k = D.incl U x F m k
  incl_iso {F m n r d e} : x.Incl U p s F m n r →
    x.Age U p s d F m → x.Age U p s e F n → d ⊆ e →
    (∃ a ∈ d, ∀ c ∈ e, c.tempo ≤ a.tempo) →
    IsIso (D.incl U x F m n)
  enter_comp {F G H m} : D.Gate U x p s F G m → D.Gate U x p s G H m →
    D.Gate U x p s F H m →
    D.enter U x F G m ≫ D.enter U x G H m = D.enter U x F H m
  enter_id {F m} : x.Grown U p s F m → D.enter U x F F m = 𝟙 _
  comm {F G m n a r} : D.Gate U x p s F G m → D.Gate U x p s F G n →
    x.Incl U p s F m n a → x.Incl U p s G m n r →
    D.incl U x F m n ≫ D.enter U x F G n = D.enter U x F G m ≫ D.incl U x G m n

structure AirRules (k : Shift x b y) (p : x.Buttons) (q : y.Buttons) (s : ℕ → ℕ) : Prop where
  passport {F m n r} : k.Air p q s F m n r →
    (D.Venue U x F m).Passport (D.Venue V y F n) (.id _) r (D.emit k F m n)
  incl {F m m' n n' r r' a c} : k.Air p q s F m n r → k.Air p q s F m' n' r' →
    x.Incl U p s F m m' a → y.Incl V q s F n n' c →
    CommSq (D.incl U x F m m') (D.emit k F m n)
      (D.emit k F m' n') (D.incl V y F n n')
  enter {F G m n a c} : k.Air p q s F m n a → k.Air p q s G m n c →
    D.Gate U x p s F G m → D.Gate V y q s F G n →
    CommSq (D.enter U x F G m) (D.emit k F m n)
      (D.emit k G m n) (D.enter V y F G n)

structure BasicLaw : Prop where
  base {I : Type} {U : UFrame I} {S : Theme I} {x : Years K S} {p s} :
    D.BaseRules U x p s
  air {I J : Type} {U : UFrame I} {V : UFrame J} {S : Theme I} {T : Theme J}
    {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y} {p q s} :
    D.AirRules k p q s

/-- Stronger mode additionally providing entry isomorphisms. -/
structure Plus : Prop where
  enter_iso {I : Type} {U : UFrame I} {S : Theme I} {x : Years K S}
    {p s F G m d} : D.Gate U x p s F G m →
    x.Age U p s d F m → x.Age U p s d G m → IsIso (D.enter U x F G m)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot
