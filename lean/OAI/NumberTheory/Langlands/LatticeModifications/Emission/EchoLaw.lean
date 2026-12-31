module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.BasicLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Feeds
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Trivial
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ShiftChains

/-!
# Replay and chaining laws of depots
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory Filter Topology
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable (D : Depot K)
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}

namespace Years

abbrev Buttons.pull (p : x.Buttons) (f : J → I) : (x.pull f).Buttons :=
  fun j => p (f j)

structure Again (x : Years K S) (f : V.Reindex U) (p : x.Buttons) (s : ℕ → ℕ)
    (F : Face) (m : S.Records) : Prop where
  src : x.Grown U p s F m
  tgt : (x.pull f).Grown V (p.pull f) s F (m.pull f)

end Years

namespace Depot

/-- Replay rules, and air comparisons with replay. -/
structure EchoRules (U : UFrame I) (x : Years K S) (p : x.Buttons) (s : ℕ → ℕ) : Prop where
  passport {J : Type} {V : UFrame J} {f : V.Reindex U} {F m} : x.Again f p s F m →
    (D.Venue U x F m).Passport (D.Venue V (x.pull f) F (m.pull f)) (.id _) 1 (D.echo x f F m)
  incl {J : Type} {V : UFrame J} {f : V.Reindex U} {F m n r a} :
    x.Incl U p s F m n r →
    (x.pull f).Incl V (p.pull f) s F (m.pull f) (n.pull f) a →
    CommSq (D.incl U x F m n) (D.echo x f F m) (D.echo x f F n)
      (D.incl V (x.pull f) F (m.pull f) (n.pull f))
  enter {J : Type} {V : UFrame J} {f : V.Reindex U} {F G m} :
    D.Gate U x p s F G m →
    D.Gate V (x.pull f) (p.pull f) s F G (m.pull f) →
    CommSq (D.enter U x F G m) (D.echo x f F m) (D.echo x f G m)
      (D.enter V (x.pull f) F G (m.pull f))
  id {F m} : x.Grown U p s F m → D.echo x (.id U) F m = 𝟙 _
  comp {J L : Type} {V : UFrame J} {W : UFrame L}
    {f : V.Reindex U} {g : W.Reindex V} {F m} :
    x.Again f p s F m → (x.pull f).Again g (p.pull f) s F (m.pull f) →
    D.echo x f F m ≫ D.echo (x.pull f) g F (m.pull f) = D.echo x (f.comp g) F m
  trivial {J : Type} {V : UFrame J} {b : U.Branch V}
    {k : Shift x b (x.pull b.base)} {F m r} :
    k.Trivial → k.Air p (p.pull b.base) s F m (m.pull b.base) r →
    D.emit k F m (m.pull b.base) = D.echo x b.reindex F m

structure ChainRules (k : Shift x b y) (p : x.Buttons) (q : y.Buttons) (s : ℕ → ℕ) : Prop where
  comp {L : Type} {W : UFrame L} {R : Theme L} {z : Years K R} {t : z.Buttons}
    {c : V.Branch W} {l : Shift y c z} {j : Shift x (b.trans c) z} {F m n o a a' r} :
    k.Chains l j →
    k.Air p q s F m n a → l.Air q t s F n o a' → j.Air p t s F m o r →
    D.emit k F m n ≫ D.emit l F n o = D.emit j F m o
  again {I' J' : Type} {U' : UFrame I'} {V' : UFrame J'}
    {f : U'.Reindex U} {g : V'.Reindex V} {b' : U'.Branch V'}
    {l : Shift (x.pull f) b' (y.pull g)} {F m n a a'} :
    k.Feeds f g l →
    k.Air p q s F m n a → l.Air (p.pull f) (q.pull g) s F (m.pull f) (n.pull g) a' →
    CommSq (D.emit k F m n) (D.echo x f F m) (D.echo y g F n)
      (D.emit l F (m.pull f) (n.pull g))

structure EchoLaw : Prop where
  replay {I : Type} {U : UFrame I} {S : Theme I} {x : Years K S} {p s} :
    D.EchoRules U x p s
  chain {I J : Type} {U : UFrame I} {V : UFrame J} {S : Theme I} {T : Theme J}
    {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y} {p q s} :
    D.ChainRules k p q s

end Depot
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
