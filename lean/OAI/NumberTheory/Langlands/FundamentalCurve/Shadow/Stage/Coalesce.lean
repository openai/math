module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.FoldBasic
public import Mathlib.Order.Filter.CountableInter

/-!
# Coalescing small sets
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage

open Cardinal
open scoped Classical

variable {k W : Type} [CommRing k] {P : Pool W} {M : Type} {m : M → Model k P}
  {B : Stage m} {ok : B.Fold → Prop}

def Fold.Binds (f : B.Fold) (X : Set P.I) (J : Finset P.I) : Prop :=
  Set.MapsTo f.row X J

lemma Fold.Binds.image {f : B.Fold} {X J} (h : f.Binds X J) {s : Finset P.I}
    (hs : ↑s ⊆ X) : s.image f.row ⊆ J := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  exact h (hs hi)


open Filter

variable (ok)

/-- A coalescence move, fixing selected rows. -/
structure Coalescence (I : Finset P.I) where
  f : B.Fold
  good : ok f
  J : Finset P.I
  subset : I ⊆ J
  fixes : f.Fixes I
  column : ∃ p : B.Rows, (∀ i ∈ I, p i = i) ∧ f.Fixes (Set.range p)
  carries : f.CarriesAll

/-- The coalescing filter: eventually any fixed finite footprint folds inside J.
Designed with countable intersection property. -/
def coalesce (I : Finset P.I) : Filter (Coalescence ok I) where
  sets := {s | ∃ X : Set P.I, X.Countable ∧ ∀ c, c.f.Binds X c.J → c ∈ s}
  univ_sets := ⟨∅,Set.countable_empty,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨X,hX,h⟩ hs
    exact ⟨X,hX,fun _ hc => hs (h _ hc)⟩
  inter_sets := by
    rintro s t ⟨X,hX,h⟩ ⟨Y,hY,h'⟩
    exact ⟨_,hX.union hY,fun _ hc =>
      ⟨h _ (fun _ hx => hc (.inl hx)),h' _ (fun _ hx => hc (.inr hx))⟩⟩

variable {ok}

lemma Merges.bind (h : B.Merges ok) {X : Set P.I} (hX : #X ≤ 𝔠) (I : Finset P.I) :
    ∃ c : Coalescence ok I, c.f.Binds X c.J := by
  obtain ⟨f,i,hf,hm,hc⟩ := h.pack (X \ I) I
    ((mk_le_mk_of_subset Set.sdiff_subset).trans hX)
    (mk_le_aleph0.trans_lt (aleph0_lt_continuum.trans P.large))
    Set.disjoint_sdiff_left
  refine ⟨⟨f,hf,_,Finset.subset_insert i _,hm.fixes,hm.column,hc⟩,?_⟩
  change f.Binds X _
  intro j hj
  by_cases he : j ∈ I
  · rw [hm.fixes.row j he]
    exact Finset.mem_insert_of_mem he
  rw [hm.row j ⟨hj,he⟩]
  exact Finset.mem_insert_self ..

lemma Merges.neBot (h : B.Merges ok) (I) : NeBot (coalesce ok I) := by
  rw [neBot_iff, Ne, ← empty_mem_iff_bot]
  rintro ⟨X,hX,he⟩
  obtain ⟨_,hc⟩ := h.bind ((mk_le_aleph0_iff.mpr hX).trans aleph0_le_continuum) I
  exact he _ hc

variable (ok) (I : Finset P.I)

instance : CountableInterFilter (coalesce ok I) := by
  constructor
  intro s hs hm
  choose X hx h using fun t : s => hm t t.2
  have : Countable s := hs
  refine ⟨_,Set.countable_iUnion hx,fun c hc => Set.mem_sInter.mpr fun t ht => ?_⟩
  exact h ⟨t,ht⟩ c (fun _ h' => hc (Set.mem_iUnion_of_mem ⟨_,ht⟩ h'))

lemma image_coalesce (s : Finset P.I) :
    ∀ᶠ c in coalesce ok I, s.image c.f.row ⊆ c.J :=
  ⟨s,s.countable_toSet,fun _ hc => hc.image le_rfl⟩

lemma model_coalesce (a) (x : (m a).R) :
    ∀ᶠ c in coalesce ok I, c.f.atModel a x ∈ (m a).onWord c.J := by
  obtain ⟨s,h⟩ := (m a).cover x
  exact (image_coalesce ok I s).mono fun c hs => (m a).mono hs (c.f.supp h)

lemma map_coalesce (x : B.Chart) :
    ∀ᶠ c in coalesce ok I, c.f.map x ∈ B.word c.J := by
  obtain ⟨s,h⟩ := x.cover
  exact (image_coalesce ok I s).mono fun c hs => B.word_mono hs (c.f.map_mem h)
