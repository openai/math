module

public import OAI.NumberTheory.Langlands.LatticeModifications.ShortDay
public import OAI.NumberTheory.Langlands.LatticeModifications.Siesta.Remit
public import OAI.NumberTheory.Langlands.LatticeModifications.Fire.Fire

/-!
# Morning inputs for a short day

Supply these along with a bare vacuum. Shelf may extend a small deck.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Supply PIT Siesta

namespace Emission.Years

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}

structure Matins (x : Years K T) (U : UFrame I) (p : x.Buttons) (δ : ℕ)
    (d : Deck U) (F : Face) (m : T.Records)
    (pay : I → Tokens → Badges) (r : I → Vacuum.RateCard) (S : I → Vacuum.Shelf)
    (b : ∀ i, Book ((x.machine m).N i) Badge) : Prop extends x.Equipped U p where
  nonempty : F.Nonempty
  decks : m.decks d F
  sound : ∀ᶠ i in U.f, (m i).Sound
  bright : x.Bright U m F
  remit : ∀ᶠ i in U.f, Remit (d.tray i) F (S i) (pay i)
  frozen : d.epoch.Frozen pay
  rated : ∀ᶠ i in U.f, Rated (d.tray i) F (pay i) (m.scale i) (r i)
  stamped : ∀ᶠ i in U.f, Stamped (d.tray i) (pay i) (b i) ((x.machine m).R i)
  heated : ∀ᶠ i in U.f, ∀ A ⊆ (m.kit i).tokens, A.Steps →
    ∀ v, p i (m i) A v → Fire.Open (x i).bench.rank v
  ashes : ∀ᶠ i in U.f, Fire.Ashes (d.epoch.inn i) (S i) δ r (fun i => (x.lamp m i).cost) b

end Emission.Years
open Emission

class MatinsLaw : Prop where
  shortDay {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {U : UFrame I} {p : x.Buttons}
      {δ : ℕ} {d : Deck U} {F : Face} {m : T.Records} {pay r S b} :
    x.Matins U p δ d F m pay r S b → x.ShortDay U p (fun _ => δ) d F m
