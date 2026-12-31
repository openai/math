module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Shears.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Pegged
public import OAI.NumberTheory.Langlands.LatticeModifications.Vacuum

/-!
# Sewing two records from an annual change of gear
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

noncomputable section

open Supply Vacuum Dust Emission Filter

variable {I : Type} {U : UFrame I} {K : Ac.{0}} [Tensor K] {T : Theme I}

namespace Shears

variable (p : Shears U) (x : Years K T) (m n : T.Records) (w : Rolls x)
variable (F : Face) (r : I → RateCard) (vol : (Col → ℝ) → ℝ)

structure Stitch : Prop where
  tempo : p.a.tempo.Valid
  nonempty : F.Nonempty
  sub : F ⊆ p.a.shape
  equipped : ∃ buttons, x.Equipped U buttons
  spigot : ∀ᶠ i in U.f, Spigot.Supply (x i).bench.rank
  records : ∀ᶠ i in U.f,
    (m i).tray = ({p.a} : Deck U).tray i ∧ (n i).tray = p.pair.tray i ∧
    (m i).Sound ∧ (n i).Sound ∧ (n i).Enlarges (m i)
  left : Poster U m r
  right : Poster U n r
  old : ∀ᶠ i in U.f, ∃ b : Book (x i).bench.N Token,
    Book.Agrees (m.kit i).tokens ((m i).tray.weaveBook (w i)) b ∧
    b.Valid (m.kit i).tokens ∧
    (x i).gear (m i) = b.grade (m.kit i).tokens
  valid : ∀ᶠ i in U.f, (w i).Valid (p.pair.tray i).badges
  flat : ∀ᶠ i in U.f, (w i).Flat (p.pair.tray i).badges
  positive : Positive U p.pair.kit F (fun i => (r i).scale)
    (fun i => p.scheme.book (p.draft i) (w i)) (fun i => (x i).lamp.cost) vol
  sorted : ∀ᶠ i in U.f, (r i).Sorted (p.pair.tray i)
  ashes : ∀ᶠ i in U.f, Fire.Ashes (p.pair.epoch.inn i) ((p.pair.tray i).shelf F) p.dim r
    (fun j => (x j).lamp.cost) (fun j => (w j).b)

end Shears

class TwillLaw : Prop where
  weal {I : Type} {U : UFrame I} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {p : Shears U} {x : Years K T} {m n w F r vol} :
    p.Stitch x m n w F r vol → p.Weal x m n w F r vol

end
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
