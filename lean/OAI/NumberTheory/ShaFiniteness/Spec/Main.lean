module

public import OAI.NumberTheory.ShaFiniteness.Statement
public import OAI.NumberTheory.ShaFiniteness.Switches
public import OAI.NumberTheory.ShaFiniteness.Twist.Approx
import OAI.NumberTheory.ShaFiniteness.Spec.Stamps
import OAI.NumberTheory.ShaFiniteness.Spec.Heights
import OAI.NumberTheory.ShaFiniteness.Descent.Bounded
import OAI.NumberTheory.ShaFiniteness.Pad.Global

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec


open OAI.NumberTheory.RankCircuits EC Filter

variable {E : Geo} {u : Param}

private lemma realize {K : Amb} [NumberField K] [IsGalois ℚ K]
    {B : Arena E u K} (c : Centered B) (C : Catalog E u) (rated : C.Rated B.p)
    {pole} (p : Pole B C.allArgs pole) (r : ∀ i, Ready B (C.L i)) :
    SeedOutput E u := by
  have le i := (r i).le
  obtain ⟨q,hq⟩ := rated.success le B.grid_le
  refine ⟨K,inferInstance,inferInstance,B,q,?_⟩
  intro e he τ M x z b
  let j : Job u := ⟨e,he,τ⟩
  obtain ⟨β,hb,hw,hv⟩ := C.code.keys j x z b
  obtain ⟨S,h⟩ := p.table (fun i => C.L (j.restrict i))
    (by simp [Nat.card_eq_fintype_card]) (fun i => r _)
    (C.terms j) (C.proper le B.grid_le j) (C.over_terms j) β hb
  refine ⟨S,fun ℓ => event S _ _ hq (rated.flash le j ℓ) ?_⟩
  intro pad σ ok flash ok'
  exact h.shift c pad σ _ _ _ _ (ok'.ver j) (ok.hor flash) (hv _) (hw _ _)

end OAI.NumberTheory.ShaFiniteness.Spec

namespace OAI.NumberTheory.ShaFiniteness
open Spec Filter

theorem reduceToSeed (approx : Seed.Approx)
    (bad : ∀ E, ∀ᶠ u in large, ¬SeedOutput E u) :
    MainStatement := by
  have : Pads := pads
  apply reduceToUnbounded
  intro E
  obtain ⟨S,hS⟩ := exists_suitable E
  filter_upwards [timing S (((supplied approx hS).and (wide hS)).and (bad E))]
    with m hm T he k
  subst m
  obtain ⟨u,⟨⟨s,w⟩,hn⟩,p,t⟩ := hm
  obtain ⟨C,rated,f⟩ := s p T t k
  obtain ⟨_,_,_,_,_,rfl,c,pole,r⟩ :=
    w p t.clean t.low t.high C.L f C.allArgs C.finite_allArgs C.alg_allArgs
  exact hn (realize c C rated pole r)

end OAI.NumberTheory.ShaFiniteness
