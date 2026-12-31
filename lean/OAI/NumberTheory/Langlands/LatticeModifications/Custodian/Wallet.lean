module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Episode
public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyBook
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsBadge

/-!
# Wallet over a badge book

An accounting register per word. Economic hypotheses are parametrized
by:

* an eligibility predicate on words;
* width assignments;
* a lag predicate (y slower than x, in a product x * y).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter Mirror Epic
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {g : I → Gear}

open Pillar (addC Cash Orchard)

variable {σ : Type}

abbrev Books (g : I → Gear) := ∀ i, Book (g i).N Badge

abbrev Books.v (b : Books g) (A : Badges) : Wire g := fun i => (b i).v A

abbrev Books.mul (b : Books g) (A B C : Badges) :
    Pair (b.v A) (b.v B) (b.v C) :=
  fun i => (b i).mul A B C

abbrev Wallet (U : UFrame I) (g : I → Gear) (S : Type*) (b : Books g) :=
  ∀ A : Badges, Register U g S (b.v A)

namespace Wallet

variable {b : Books g}

structure Trusted (O : Orchard σ) (p : Wallet U g O.S b) (L : Shelves g)
    (d : ℝ → ℝ) (x : Badges → σ → ℝ)
    (ok : Badges → Prop) (lag : Badges → Badges → Prop) : Prop where
  weather : Weather U O L
  dimmer : Dimmer d
  promising {A} : ok A → (p A).Promising O L (x A)
  add {A B C} : ok A → ok B → ok C → CatWords A B C → x C = x A + x B
  blend {A B C} : ok A → ok B → ok C → CatWords A B C →
    ∃ proto, (p A).Blend (p B) (p C) (b.mul A B C) proto
  par {A B C} : ok A → ok B → ok C → CatWords A B C → lag B A →
    Par (p A).money (p C).money
  warm {A B C} : ok A → ok B → ok C → CatWords A B C → lag B A →
    (p A).Warm O (p B) (p C) L d (x A) (x B) (b.mul A B C)

namespace Trusted

variable {O : Orchard σ} {p : Wallet U g O.S b} {L : Shelves g}
    {d : ℝ → ℝ} {x : Badges → σ → ℝ}
    {ok : Badges → Prop} {lag : Badges → Badges → Prop}
    (h : p.Trusted O L d x ok lag) {A B C : Badges}

include h

lemma deal (ha : ok A) (hb : ok B) (hc : ok C)
    (hm : CatWords A B C) (hl : lag B A) :
    (p A).Deal O (p B) (p C) L d (x A) (x B) (b.mul A B C) where
  ctx := h.promising ha
  slow := h.promising hb
  prod := h.add ha hb hc hm ▸ h.promising hc
  blend := h.blend ha hb hc hm
  par := h.par ha hb hc hm hl
  dimmer := h.dimmer
  warm := h.warm ha hb hc hm hl

lemma securities [EpisodeKit] (ha : ok A) :
    (p A).Securities O L (x A) :=
  EpisodeKit.securities h.weather (h.promising ha)

lemma earns [EpisodeKit] (ha : ok A) (hb : ok B) (hc : ok C)
    (hm : CatWords A B C) (hl : lag B A) :
    (p A).Earns O (p B) (p C) L (x A) (x B) (b.mul A B C) :=
  EpisodeKit.earns h.weather (h.deal ha hb hc hm hl)

end Trusted
end Wallet

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
