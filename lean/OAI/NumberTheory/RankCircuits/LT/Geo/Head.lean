module

public import OAI.NumberTheory.RankCircuits.LT.Geo.FiberRow
public import OAI.NumberTheory.RankCircuits.LT.Geo.Gallery
public import OAI.NumberTheory.RankCircuits.LT.Base.Product

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory Filter Topology Set
open scoped CompactlySupported

open XL.Auto

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

variable {K : Type} [Field K] [NumberField K]

variable {t : Flight F E}

abbrev Hall (K : Type) [Field K] [NumberField K] (S : Finset Row) :=
  ∀ r : S, GL2 (B K r)

abbrev Param (K : Type) [Field K] [NumberField K] (S : Finset Row) :=
  ∀ r : S, B K r × B K r

def head (K : Type) [Field K] [NumberField K] (S : Finset Row) : GL2 (Ade K) →* Hall K S :=
  MonoidHom.pi (fun r => Ade.getG r)

abbrev Deck (q : Token t) (S : Finset Row) :=
  ∀ r : S, (q.loc r).torus

def radial (q : Token t) (S : Finset Row) : Deck q S → Param E S :=
  Pi.map (fun r => q.radial r)

namespace Side

variable (s : Side t K) (S : Finset Row)

def castH : Hall K S → Param E S := Pi.map (fun r => s.castB r)

def orbitH (δ : GL2 K) : Hall K S → Hall K S :=
  Pi.map (fun r => whirl (B.map r s.σ) (B.diagG r δ))

def inc (q : Token t) : Deck q S →* Hall K S :=
  MonoidHom.piMap (fun r => (q.loc r).inc (B.map _ s.i))

theorem ribbon {q δ} (h : s.Solves q δ) :
    ∀ᶠ A in atTop, ∀ (μ : Measure (Hall K A)) [μ.IsHaarMeasure],
      Ribbon μ (s.castH A) (s.orbitH A δ) (s.inc A q) (radial q A) 1 := by
  obtain ⟨D,hd,r⟩ := s.fiber_row h
  filter_upwards [Ade.rational_pf hd] with A hA μ _
  have e : ∏ a : A, ‖(D : Ground a)‖ = 1 :=
    (Finset.prod_attach A _).trans hA
  rw [← e]
  exact Ribbon.pi μ (fun a : A => r a)

end Side

end OAI.NumberTheory.RankCircuits.LT.Geo
