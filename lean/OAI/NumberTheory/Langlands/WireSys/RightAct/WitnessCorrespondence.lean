module

public import OAI.NumberTheory.Langlands.WireSys.RightAct.WireCorrespondence
public import OAI.NumberTheory.Langlands.WireSys.Roots
public import OAI.NumberTheory.Langlands.WireSys.Emb.RootDeck
import OAI.NumberTheory.Langlands.WireSys.Match
import OAI.NumberTheory.Langlands.PP.Prod

/-!
# Galois correspondence via witness, moments and root extensions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open CategoryTheory.Langlands

open scoped Ac


variable {C : Ac.{0}} [Tensor C] {R S T : WireSys C} {X : C}
  [S.Attained] [S.Independent] [S.HasTransverse] [WitnessAPI]
  (tails : Transverse.Tails S.mass)
  {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {a : S.RightAct G} (ha : a.IsContinuous)
include tails ha

namespace RightAct

theorem extends_of_witness : a.Extends := by
  intro R T _ i j f h
  let s (b : Σ X, R.pred X) : Set G := {g | j (a.act g (i b.2)) = f b.2}
  have d : Directed (· ⊇ ·) s := by
    rintro ⟨X,x⟩ ⟨Y,y⟩
    let u := R.prod x y
    have k {Z} (p : R.pred Z) (t : Mor (bip X Y) Z) (e : R.map t u = p) :
        s ⟨_,u⟩ ⊆ s ⟨_,p⟩ := by
      subst p
      intro g (hg : j (a.act g (i u)) = f u)
      change j (a.act g (i (R.map t u))) = f (R.map t u)
      simp only [RawPP.Hom.app_map, hg]
    exact ⟨⟨_,u⟩, k _ _ (R.map_fst_prod ..), k _ _ (R.map_snd_prod ..)⟩
  have c b : IsClosed (s b) := isClosed_eq (j.isometry.continuous.comp (ha _)) continuous_const
  have : Nonempty (Σ X, R.pred X) := ⟨⟨tUnit C,⊤⟩⟩
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed s d
    (fun _ => match_single tails ha h _) (fun b => (c b).isCompact) c
  exact ⟨g, Emb.ext fun p => Set.mem_iInter.mp hg ⟨_,p⟩⟩

theorem deck_all {f : S.Emb S} (h : ∀ {X} (x : S.pred X), (a.fix Set.univ).mem x → f x = x) :
    ∃ g, a.act g = f := by
  obtain ⟨g,hg⟩ := extends_of_witness tails ha (i := .id S) (j := .id S) (f := f)
    (fun _ x hx => ⟨x, (h x hx).symm, rfl⟩)
  exact ⟨g, hg⟩

theorem correspondence (eff : EffectiveTheorem.{0}) (hi : Function.Injective a.act) :
    a.Correspondence where
  fix_anti := a.fix_anti
  attained s := (a.attainClosed_fix s).attained
  closed U := by
    change IsClosed {g | ∀ ⦃X⦄ (p : S.pred X), U.mem p → a.act g p = p}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun p =>
      isClosed_iInter fun _ => isClosed_eq (ha p) continuous_const
  embeddings := extends_of_witness tails ha
  fixer_fix H h := by
    refine le_antisymm ?_ ((a.subset_fixer_iff H (a.fix H)).mpr le_rfl)
    have := isCompact_iff_compactSpace.mp h.isCompact
    intro g hg
    obtain ⟨k,hk⟩ := deck_all tails (a := a.comp H.subtype) (ha.comp continuous_subtype_val)
      (f := a.act g) (fun x hx => hg x (fun z hz => hx ⟨z,hz⟩ trivial))
    exact (hi (show a.act k.val = _ from hk)) ▸ k.property
  fix_fixer U h hu := by
    refine le_antisymm ?_ ((a.subset_fixer_iff _ U).mp (Set.Subset.refl (a.fixer U : Set G)))
    have r : U.incl.RootGen := rootGen tails ha (by simpa)
    have e := r.fix_deck eff
    simpa only [Emb.range_incl] using (show a.fix (a.fixer U) ≤ U.incl.range from by
      rw [← e]
      intro X x hx d _
      have he {Y} (y : S.pred Y) (hy : U.mem y) : U.incl.deckAct.act d y = y :=
        U.incl.deckAct_app d ⟨y,hy⟩
      obtain ⟨g,hg⟩ := deck_all tails ha (fun y hy => he y (h hy))
      rw [← hg] at he ⊢
      exact hx g (fun _ => he))

end RightAct
end OAI.NumberTheory.Langlands.WireSys
