module

public import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.WireSys.ActUnion
import OAI.NumberTheory.Langlands.WireSys.Extend
import OAI.NumberTheory.Langlands.WireSys.Emb.Factor

/-!
# Maximal extension lemma
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac


variable {C : Ac} [Tensor C] {R S T : WireSys C}

/-- Partial embedding, domain a subsystem. -/
structure PartialEmbedding (S T : WireSys C) where
  dom : S.Sub
  emb : dom.sys.Emb T

namespace PartialEmbedding

instance : Preorder (PartialEmbedding S T) where
  le f g := ∃ h : f.dom ≤ g.dom, g.emb.comp (Sub.inclusion h) = f.emb
  le_refl _ := ⟨le_rfl, Emb.ext fun _ => rfl⟩
  le_trans := by
    rintro a b c ⟨h,hb⟩ ⟨k,hc⟩
    refine ⟨h.trans k, ?_⟩
    rw [← hb, ← hc]
    exact Emb.ext fun _ => rfl

theorem dom_mono : Monotone (dom (S := S) (T := T)) :=
  fun _ _ h => h.choose

theorem chain (c : Set (PartialEmbedding S T)) (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) :
    BddAbove c := by
  let d (a : c) := a.val.dom
  have := hne.coe_sort
  have hdir : Directed (· ≤ ·) d := by
    intro i j
    obtain ⟨k,hk,hi,hj⟩ := hc.directedOn _ i.property _ j.property
    exact ⟨⟨k,hk⟩, dom_mono hi, dom_mono hj⟩
  obtain ⟨g,hg⟩ := (Sub.pairCover_iSup hdir).glue (fun i => i.val.emb) (by
    intro i j X x y hxy
    obtain ⟨k,-,⟨hi,hi'⟩,⟨hj,hj'⟩⟩ := hc.directedOn _ i.property _ j.property
    rw [← hi', ← hj', Emb.comp_app, Emb.comp_app]
    exact congrArg k.emb.app (k.dom.incl.injective (congrArg (⨆ i, d i).incl.app hxy)))
  exact ⟨⟨_, g⟩, fun _ ha => ⟨le_iSup d ⟨_, ha⟩, hg ⟨_, ha⟩⟩⟩

theorem exists_le_max (x : PartialEmbedding S T) : ∃ y, x ≤ y ∧ IsMax y := by
  obtain ⟨y,hle,_,hy⟩ := zorn_le_nonempty₀ Set.univ (by
    intro c _ hc a ha
    obtain ⟨y,hy⟩ := chain c hc ⟨a,ha⟩
    exact ⟨y,trivial, fun _ h => hy h⟩) x trivial
  exact ⟨y,hle, fun _ => hy trivial⟩

end PartialEmbedding

/-- Given a common domain with embeddings into attained systems, extend it maximally
(moreover it will then be attained). -/
theorem Emb.exists_maximal_extension [S.Attained] [T.Attained] (f : R.Emb S) (g : R.Emb T) :
    ∃ (U : S.Sub) (d : R.Emb U.sys) (e : U.sys.Emb T),
      U.sys.Attained ∧ U.incl.comp d = f ∧ e.comp d = g ∧
      ∀ {V : S.Sub} (i : U.sys.Emb V.sys) (e' : V.sys.Emb T),
        V.incl.comp i = U.incl → e'.comp i = e → V ≤ U := by
  obtain ⟨⟨U,e⟩,⟨h,he⟩,hm⟩ := PartialEmbedding.exists_le_max
    ⟨_, g.comp (f.rangeRestrict.inv f.rangeRestrict_surjective)⟩
  change f.range ≤ U at h
  change e.comp (Sub.inclusion h) = g.comp _ at he
  obtain ⟨k,hk,-⟩ := U.extend_attain e
  have hue : U.attain = U :=
    le_antisymm (PartialEmbedding.dom_mono (hm (b := ⟨_,k⟩) ⟨_,hk⟩)) U.le_attain
  refine ⟨U, (Sub.inclusion h).comp f.rangeRestrict, e,
    by rw [← hue]; infer_instance, ext fun _ => rfl, ?_, ?_⟩
  · rw [← comp_assoc, he, comp_assoc, inv_comp, comp_id]
  intro V i e' hi he'
  have huv : U ≤ V := by
    simpa [hi] using V.incl.range_comp_le i
  have : i = Sub.inclusion huv := ext fun x =>
    V.incl.injective (congrArg (·.app x) hi)
  subst i
  exact PartialEmbedding.dom_mono (hm (b := ⟨_,e'⟩) ⟨_,he'⟩)

end OAI.NumberTheory.Langlands.WireSys
