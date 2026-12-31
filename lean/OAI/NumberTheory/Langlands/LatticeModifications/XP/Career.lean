module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Twinkle
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw

/-!
# XP career law: elementary steps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open _root_.CategoryTheory DG PIT Supply Emission

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J} {x : Years K S} {y : Years K T} {b : U.Branch V}

structure Boost (U : UFrame I) (p : x.Buttons) (s : ℕ → ℕ)
    (g : Face) (a : ℚ) (t : Narrow x) (m n : S.Records)
    (r : ℝ) : Prop extends x.Incl U p s g m n r where
  left : t.Backed U g a m p s
  right : t.Backed U g a n p s
  aligns : ∀ᶠ i in U.f, (t i).Aligns g (m i) (n i)

class BoostLaw : Prop where
  forth {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {t : Narrow x}
    {U p s g a m n r} (c z) :
    Boost U p s g a t m n r →
    BP.Fly c (railPath g) (t.gadget U g a m z) (t.gadget U g a n z)
      ((bareDepot K c).incl U x g m n) r
  back {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {t : Narrow x}
    {U p s g a m n r d e} (c z) [IsIso ((bareDepot K c).incl U x g m n)] :
    Boost U p s g a t m n r →
    x.Age U p s d g m → x.Age U p s e g n → d ⊆ e →
    (∃ i ∈ d, ∀ j ∈ e, j.tempo ≤ i.tempo) →
    BP.Fly c (railPath g) (t.gadget U g a n z) (t.gadget U g a m z)
      (inv ((bareDepot K c).incl U x g m n)) r⁻¹

structure Shine (k : Shift x b y) (p : x.Buttons) (q : y.Buttons) (s : ℕ → ℕ)
    (g : Face) (a : ℚ) (t : Narrow x) (u : Narrow y)
    (m : S.Records) (n : T.Records) (r : ℝ) : Prop extends k.Air p q s g m n r where
  left : t.Backed U g a m p s
  right : u.Backed V g a n q s
  twinkles : Twinkles k.calendar g t u m n

class ShineLaw : Prop where
  forth {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J} {x : Years K S} {y : Years K T} {b : U.Branch V}
    {k : Shift x b y} {p q s g a t u m n r} (c z) :
    Shine k p q s g a t u m n r →
    BP.Fly c (railPath g) (t.gadget U g a m z) (u.gadget V g a n z)
      ((bareDepot K c).emit k g m n) r

variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}

def BackedRows (π : (W.bind Z).Reindex U) (p : x.Buttons) (s : ℕ → ℕ)
    (g : Face) (a : ℚ) (t : Narrow x) (m : S.Records) :=
  ∀ᶠ i in W.f, (t.pull (π.piece i)).Backed (Z i) g a
    (m.pull (π.piece i)) (p.pull (π.piece i)) s

abbrev pods (π : (W.bind Z).Reindex U) (g : Face) (a : ℚ) (t : Narrow x)
    (m : S.Records) (z : Seal.Mode) (i : L) :=
  (t.pull (π.piece i)).gadget (Z i) g a (m.pull (π.piece i)) z

structure Spread (π : (W.bind Z).Reindex U) (p : x.Buttons) (s : ℕ → ℕ)
    (g : Face) (a : ℚ) (t : Narrow x) (m : S.Records) : Prop extends x.Choir π p s g m where
  left : t.Backed U g a m p s
  right : BackedRows π p s g a t m

class SpreadLaw : Prop where
  takes {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {U : UFrame I} {S : Theme I} {x : Years K S} {t : Narrow x}
    {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
    {π : (W.bind Z).Reindex U} {p s g a m} (c z) :
    Spread π p s g a t m →
    ∃ G, BP.Takes c (railPath g) (t.gadget U g a m z) W (pods π g a t m z)
      ((bareDepot K c).scan x π g m) G 1

end OAI.NumberTheory.Langlands.LatticeModifications.XP
