module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Career
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Fires

/-!
# Qualified direct career
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open _root_.CategoryTheory DG PIT Supply Emission

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J} {x : Years K S} {y : Years K T} {b : U.Branch V}

/-- XP candidate station during a walk in a tempo band. -/
structure Stand (β : TempoBand U) (p : x.Buttons) (s : ℕ → ℕ)
    (A : S.Patch) (g F : Face) (d : Deck U) (m : S.Records) : Prop where
  over : β.Over d F
  covers : d.Covers g
  ok : A.OK d m
  age : x.Age U p s d g m

/-- Enough durability to walk. -/
structure Oath (β : TempoBand U) (p : x.Buttons) (s : ℕ → ℕ)
    (A : S.Patch) (g F : Face) (a : ℚ) (t : Narrow x) : Prop where
  backed {d m} : Stand β p s A g F d m → t.Backed U g a m p s
  aligns {d e m n} :
    Stand β p s A g F d m → Stand β p s A g F e n →
    d ⊆ e → Theme.Agree d m n → x.Incl U p s g m n 1 →
    ∀ᶠ i in U.f, (t i).Aligns g (m i) (n i)

structure Kindle (k : Shift x b y) (p : x.Buttons) (q : y.Buttons) (s : ℕ → ℕ)
    (B : T.Patch) (g F : Face) (i : S.Pad U) (j : T.Pad V)
    (a : ℚ) (t : Narrow x) (u : Narrow y) : Prop where
  backed : t.Backed U g a i.data p s
  twinkles {n} : k.Boarded B i n → Twinkles k.calendar g t u i.data n
  oath : ∃ γ, Shift.Delivers.Rampart y q s B g F (i.tempo.roll b) j γ ∧
    Oath γ q s B g F a u

class PyreLaw : Prop where
  trip {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J} {x : Years K S} {y : Years K T} {b : U.Branch V}
    {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
    {k : Shift x b y} {π : (W.bind Z).Reindex V}
    {p q s B g F i j a t u r} (c z) :
    k.Fires p q s B π g F i j r →
    Kindle k p q s B g F i j a t u →
    BackedRows π q s g a u j.data →
    BP.Trip c (railPath g) (t.gadget U g a i.data z) W (pods π g a u j.data z)
      ((bareDepot K c).sendOff k B π g F i j) r

end OAI.NumberTheory.Langlands.LatticeModifications.XP
