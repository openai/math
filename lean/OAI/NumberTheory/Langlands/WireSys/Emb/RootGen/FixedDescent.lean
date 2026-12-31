module

public import OAI.NumberTheory.Langlands.WireSys.Roots
public import OAI.NumberTheory.Langlands.WireSys.Emb.SplitBalanced
public import OAI.NumberTheory.Langlands.WireSys.Emb.RootDeck

/-!
# Descending constants through a root extension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open CategoryTheory.Langlands

open scoped Ac


variable {C : Ac.{0}} [Tensor C] {R S T : WireSys C} {X : C}
  [S.Attained] [S.Independent] [S.HasTransverse] [WitnessAPI]
  (tails : Transverse.Tails S.mass) [R.Attained]
  [T.Independent] [T.Attained] {f : R.Emb S} {G : Type*} [Group G] {a : S.RightAct G}

include tails

theorem Emb.RootGen.descend_constants (hf : f.RootGen) (eff : EffectiveTheorem.{0})
    (sta : a.Stable f.range)
    (dis : ∀ {X} (x : S.pred X), (∃ K, IsCompact K ∧ ∀ g, a.act g x ∈ K) →
      (a.fix Set.univ).mem x)
    (i : T.Emb S) (cap : i.range = f.range ⊓ a.fix Set.univ)
    (abs : T.AllSplit) :
    a.fix Set.univ ≤ f.range := by
  have := hf.compactDeck
  let U := a.fix Set.univ
  have d : f.deckAct.Stable U :=
    fun g _ _ hx => dis _ (hf.orbit_compact sta hx g)
  let ii := U.lift i (fun x => (show (f.range ⊓ U).mem (i x) from cap ▸ ⟨x,rfl⟩).2)
  have : U.sys.Attained := (a.attainClosed_fix _).attained
  have gen : ii.RootGen := by
    apply RightAct.rootGen (S := U.sys) tails (f.isContinuous_deckAct.restrict d)
    intro X x hx
    have hh : (f.deckAct.fix Set.univ).mem (U.incl x) :=
      fun g _ => congrArg (U.incl (X := X)) (hx g trivial)
    rw [hf.fix_deck eff] at hh
    obtain ⟨y,hy⟩ := show i.range.mem _ from cap.symm ▸ (show (f.range ⊓ U).mem _ from ⟨hh,x.property⟩)
    exact ⟨y,U.incl.injective hy⟩

  have sur : ii.Surjective := Emb.RootGen.surj_of_split (.id T) gen (Emb.splitsBalanced_id abs)
  intro X x hx
  obtain ⟨y,hy⟩ := sur ⟨x,hx⟩
  exact (cap.le (show i.range.mem x from ⟨y,congrArg (U.incl (X := X)) hy⟩)).1

end OAI.NumberTheory.Langlands.WireSys
