module

public import OAI.NumberTheory.Langlands.WireSys.Emb.RootGen
public import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
import OAI.NumberTheory.Langlands.WireSys.Root
import OAI.NumberTheory.Langlands.CocycleBalance
import OAI.MeasureTheory.Langlands.LocallyCompactPolish

/-!
# Splitting balanced roots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Emb

open MeasureTheory.Langlands

open scoped Ac


universe v

variable {C : Ac.{v}} [Tensor C] {R S T E : WireSys C} {X Y : C}
attribute [local instance 90] polishSpace_of_lc

/-- Split all balanced Lie cocycles from the domain. -/
def SplitsBalanced (f : R.Emb S) : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] {X} {p : R.Label (X ⊗ₒ X) G},
    R.Balanced X p → S.CanSplit X (f.label p)

theorem SplitsBalanced.before {f : R.Emb S} (h : f.SplitsBalanced) (g : T.Emb R) :
    (f.comp g).SplitsBalanced := by
  intro G _ _ _ _ _ X p hp
  rw [comp_label]
  exact h (hp.emb g)

theorem splitsBalanced_id (hs : S.AllSplit) : (Emb.id S).SplitsBalanced := by
  intro G _ _ _ _ _ X p hp
  simpa using hs G X p hp.toIsCocycle

theorem SplitsBalanced.surj [S.Complete] [S.Independent] {f : R.Emb S} (hf : f.SplitsBalanced) (h : f.Surjective) :
    (Emb.id R).SplitsBalanced := by
  intro G _ _ _ _ _ X p hp
  obtain ⟨u,hu⟩ := hf hp
  have hv := hu.emb (f.inv h)
  rw [← comp_label, inv_comp] at hv
  exact ⟨_,hv⟩

variable [S.Independent] [S.Attained]

theorem RootGen.surj_of_split [R.Independent] [R.Attained] {f : R.Emb S} (i : T.Emb R)
    (hf : (f.comp i).RootGen) (hi : i.SplitsBalanced) : f.Surjective := by
  rw [surjective_iff]
  apply hf f.attainClosed_range
  refine ⟨f.range_comp_le i, ?_⟩
  intro G _ _ _ _ _ X p u hp hu
  rw [comp_label] at hu
  exact hasLabel_of_canSplit (hi hp) ((i.mass_eq X) ▸ hp.pos) hu

end OAI.NumberTheory.Langlands.WireSys.Emb

