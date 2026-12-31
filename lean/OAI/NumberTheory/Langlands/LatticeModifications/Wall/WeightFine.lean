module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portrait
public import OAI.NumberTheory.Langlands.Plaques.WeightFD

/-!
# Common coin refinement

We say P holds after sufficiently fine coin subdivision when

* once the level U is sufficiently small (for all compact open
  subgroups contained in some neighborhood of one),
* retaining just coins satisfying independence over some fixed
  compact pitch-zero range,

P holds at the level and coin. Portrait colorability ensures this
is a genuine testing regime.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Topology.Langlands

open Filter _root_.Topology Set
variable {R : Roster}

def OnPitchZero (O : Set R.JAll) := ∀ j ∈ O, ∀ i, R.pitch (j i) = 0

namespace Setting

structure CoinProbe (D : Setting R) where
  V : Subgroup R.JAll
  plaque : Set D.D

private lemma shrink {D : Setting R} {V} {c} {I O : Set R.JAll} (s : I ⊆ O)
    (h : D.plaques.Coin V O c) : D.plaques.Coin V I c :=
  ⟨h.small,h.fixed,fun _ g => h.indep _ ⟨s g.1,g.2⟩⟩

def fine (D : Setting R) : Filter D.CoinProbe where
  sets := {t | ∃ s ∈ 𝓝 (1:R.JAll), ∃ O, IsCompact O ∧ OnPitchZero O ∧
    ∀ ⦃V⦄, IsCO V → (V : Set R.JAll) ⊆ s →
    ∀ ⦃c⦄, D.plaques.Coin V O c → (⟨V,c⟩ : D.CoinProbe) ∈ t}
  univ_sets := ⟨univ,univ_mem,∅,isCompact_empty,by simp [OnPitchZero],by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨s,h,O,k,z,g⟩ le
    exact ⟨s,h,O,k,z,fun _ a b _ c => le (g a b c)⟩
  inter_sets := by
    rintro _ _ ⟨s,h,O,k,z,g⟩ ⟨t,i,W,l,y,f⟩
    refine ⟨_,inter_mem h i,_,k.union l,?_,?_⟩
    · rintro j (h|h)
      · exact z _ h
      · exact y _ h
    · exact fun _ a b _ c =>
        ⟨g a (b.trans inter_subset_left) (shrink subset_union_left c),
         f a (b.trans inter_subset_right) (shrink subset_union_right c)⟩

end Setting

structure AfterFine (D : Setting R)
    (P : Subgroup R.JAll → Set D.D → Prop) : Prop where
  valid : R.Valid
  portrait : D.Portrait
  event : ∀ᶠ x in D.fine, P x.V x.plaque

lemma AfterFine.select {D : Setting R}
    {P : Subgroup R.JAll → Set D.D → Prop} (e : AfterFine D P)
    {t} (ht : t ∈ 𝓝 (1:R.JAll)) :
    ∃ (V : Subgroup R.JAll) (O : Set R.JAll),
      (V : Set R.JAll) ⊆ t ∧ IsCO V ∧ D.plaques.Colorable V (O \ V) ∧
      ∀ c, D.plaques.Coin V O c → P V c := by
  have := e.valid
  obtain ⟨s,h,O,k,z,g⟩ := e.event
  obtain ⟨V,a,b⟩ := exists_isCO_le (inter_mem h ht)
  exact ⟨V,O,b.trans inter_subset_right,a,e.portrait V a O k z,
    fun _ c => g a (b.trans inter_subset_left) c⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
