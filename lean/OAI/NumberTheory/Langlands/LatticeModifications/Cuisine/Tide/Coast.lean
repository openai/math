module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Sample
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Skiff
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready

/-!
# Path geometry law for Tide; includes the sample consequence.

No renewal here. This supports the high crossing theorem. The hard
premises of this law are (upstream) two versions of transport through
a Station:
 * at a pin, neutral zigzag through Swells with year widths ordered
   on steps;
 * generally, Hardy zigzag through Swarms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

variable [Serre.Available.{0}]

section
variable {K : Ac.{0}} [Tensor K]
variable {I : Type}

def Punt (x : Lot K I) :=
  ∀ {q a w d c b w' d'}, Ship x q a w d c → Ship x q b w' d' c →
    ∃ i, Current x.hedge.st x.v.lamp True (Swarm x.hedge.st q) a b i
end

class Coast : Prop where
  paths {K : Ac.{0}} [Tensor K]
      {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
      {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : S.Records} :
    Primed U p s F m → Moored (x.harbor U F m) ∧ Punt (x.harbor U F m)
  sample_high {K : Ac.{0}} [Tensor K]
      {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
      {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : S.Records}
      {J : Type} {W : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
      {π : (W.bind V).Reindex U}
      {Z : Type} [GeneralizedBooleanAlgebra Z]
      {r : Recipe U (x.lamp m) Z} {r' : ∀ j, Recipe (V j) (rowLamp π x m j) Z}
      {ink : Inlay (x.harbor U F m) Z} {ink' : ∀ j, Inlay (rowHarbor π x F m j) Z}
      {w : Qty → (J → Qty) → Prop} {P : Qty → Prop} {R : J → Qty → Prop} :
    Primed U p s F m →
    (∀ᶠ j in W.f, Primed (V j) (rowButtons π p j) s F (rowRecords π m j)) →
    (∀ q qs, w q qs → P q ∧ ∀ᶠ j in W.f, R j (qs j) ∧ F.White (qs j)) →
    Live (m.station U F) r P →
    (∀ᶠ j in W.f, Live (rowStation π F m j) (r' j) (R j)) →
    Backs P ink r →
    (∀ᶠ j in W.f, Backs (R j) (ink' j) (r' j)) →
    SampleSails π w ink ink' →
    SampleCross π x F m w r r'

variable [Coast]
variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {S : Theme I} {x : Years K S}
variable {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : S.Records}


theorem Primed.moored (h : Primed U p s F m) : Moored (x.harbor U F m) :=
  (Coast.paths h).1

theorem Primed.punt (h : Primed U p s F m) : Punt (x.harbor U F m) :=
  (Coast.paths h).2

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
