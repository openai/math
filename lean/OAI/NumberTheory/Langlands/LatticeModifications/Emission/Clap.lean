module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ScanLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop

/-!
# Clips contain a dense subgraph
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

open Supply

def Claps (c : Seal.Mode) [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I L : Type} {S : Theme I} {U : UFrame I} {W : UFrame L}
    {H : L → Type} {Z : ∀ i, UFrame (H i)}
    (x : Years K S) (π : (W.bind Z).Reindex U)
    (F : Face) (m : S.Records) : Prop :=
  ∃ G : Graph, ∃ f : G.Map ((x.clips π F m).grove.seeds F.plainHead.eff),
    (x.scene U F m).Dense c (f.comp ((x.clips π F m).forget F.plainHead.eff))

class ClapLaw : Prop where
  holds [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
      {I L : Type} {S : Theme I} {U : UFrame I} {W : UFrame L}
      {H : L → Type} {Z : ∀ i, UFrame (H i)}
      {x : Years K S} {π : (W.bind Z).Reindex U}
      {F : Face} {m : S.Records} {p : x.Buttons} {s : ℕ → ℕ} :
    x.Choir π p s F m → (x.clips π F m).Valid ∧ ∀ c, Claps c x π F m

variable [ClapLaw] [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I L : Type} {S : Theme I} {U : UFrame I} {W : UFrame L}
    {H : L → Type} {Z : ∀ i, UFrame (H i)}
    {x : Years K S} {π : (W.bind Z).Reindex U}
    {F : Face} {m : S.Records} {p : x.Buttons} {s : ℕ → ℕ}

theorem Years.Choir.clips_valid (h : x.Choir π p s F m) :
    (x.clips π F m).Valid :=
  (ClapLaw.holds h).1

theorem Years.Choir.clips_dense (h : x.Choir π p s F m) (c : Seal.Mode) :
    Claps c x π F m :=
  (ClapLaw.holds h).2 c

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
