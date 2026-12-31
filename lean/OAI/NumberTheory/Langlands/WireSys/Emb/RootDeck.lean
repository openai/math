module

public import OAI.NumberTheory.Langlands.WireSys.Emb.RootGen.RootLift

/-!
# Deck of any root extension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Emb

open scoped Ac


universe v

variable {C : Ac.{v}} [Tensor C] {R S T E : WireSys C} {X Y : C}

def idleCore (R : WireSys C) : R.RightAct Unit where
  act _ := .id _
  act_one := rfl
  act_mul _ _ := rfl

abbrev DeckGroup (f : R.Emb S) := (idleCore R).Lift f

abbrev deckAct (f : R.Emb S) := (idleCore R).actLift f

theorem isContinuous_deckAct (f : R.Emb S) : f.deckAct.IsContinuous :=
  RightAct.isContinuous_actLift ..

theorem deckAct_app (f : R.Emb S) (g : f.DeckGroup) (x : R.pred X) :
    f.deckAct.act g (f x) = f x :=
  g.iso_app x

variable [S.Independent] [S.Attained] {f : R.Emb S}

theorem RootGen.deck_mem (hf : f.RootGen) (e : S.Emb S) (h : e.comp f = f) :
    ∃ g, f.deckAct.act g = e :=
  ⟨⟨(), e, hf.surjective e h, h⟩,rfl⟩

theorem RootGen.compactDeck (hf : f.RootGen) : CompactSpace f.DeckGroup := by
  refine hf.compactLift (a := idleCore R) ?_ (fun _ _ => continuous_const)
  intro k G _ _ _ _ _ X p _ h
  exact h

theorem RootGen.fix_deck [R.Attained] (hf : f.RootGen) (eff : EffectiveTheorem.{v}) :
    f.deckAct.fix Set.univ = f.range := by
  ext X x
  refine ⟨fun h => hf.fixed eff x (fun e he => ?_), ?_⟩
  · obtain ⟨g,rfl⟩ := hf.deck_mem e he
    exact h g trivial
  · rintro ⟨y,rfl⟩ g _
    exact f.deckAct_app g y


variable {G : Type*} [Group G] {a : S.RightAct G}

theorem RootGen.orbit_compact (hf : f.RootGen) (sta : a.Stable f.range)
    {x : S.pred X} (hx : (a.fix Set.univ).mem x) (g : f.DeckGroup) :
    ∃ K, IsCompact K ∧ ∀ k, a.act k (f.deckAct.act g x) ∈ K := by
  have := hf.compactDeck
  refine ⟨_, isCompact_range (f.isContinuous_deckAct x), fun k => ?_⟩
  obtain ⟨h,hh⟩ := hf.deck_mem
    ((a.act k).comp ((f.deckAct.act g).comp (a.act k⁻¹)))
    (ext fun p => by
      obtain ⟨q,hq⟩ := sta k⁻¹ ⟨p,rfl⟩
      simp only [comp_app, ← hq, deckAct_app]
      rw [hq, a.act_act_inv])
  refine ⟨h, ?_⟩
  change f.deckAct.act h x = _
  rw [hh, comp_app, comp_app, hx _ trivial]

end OAI.NumberTheory.Langlands.WireSys.Emb
