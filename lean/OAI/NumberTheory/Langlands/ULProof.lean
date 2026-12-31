module

public import OAI.NumberTheory.Langlands.DepthUL
import OAI.NumberTheory.Langlands.ULPlan.ULSub
import OAI.NumberTheory.Langlands.Length.H
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Depths on measured ultralimits

Depth pushes onto depth along the image of a raw map with negligible
cokernel: use the cellwise numerical bound from balance. Passing through roofs
gives depth functoriality. On actual subquotients we can then calculate on
literal representatives; use balance to characterize the annihilator.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open Depths Filter
open scoped Ac Topology

universe u v

namespace ULPlan

theorem coker_bound {C : Ac} [Abel C] [Depths C] (ℓ : Length C ℝ) [ℓ.Balanced]
    {X Y : C} (t : ℝ) (f : Mor X Y) :
    ℓ.sb (D t Y) - ℓ.sb (f.push (D t X)) ≤ ℓ Y - ℓ.rk f := by
  have e : f.push (D t X) = f.range.incl.push (D t f.range.obj) := by
    rw [← push_D t f.factor_epic, ← Mor.seq_push, Mor.factor_incl]
  rw [e, ℓ.sb_push_monic f.range.incl_monic, ℓ.sb_D, ℓ.sb_D]
  change _ ≤ _ - ℓ f.range.obj
  linarith only [ℓ.h_sub f.range t]

variable [Serre.Available.{max u v}]
variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
    [∀ i, Depths (C i)] (P : ULPlan U C)

def dep (t : ℝ) (X : P.cat) : Sb X := P.sub X fun i => D t (X.rep i)
def ann (t : ℝ) (X : P.cat) : Sb X := P.sub X fun i => K t (X.rep i)

variable {X Y : P.cat}

theorem raw_dep_le (t : ℝ) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (P.map X Y f).push (P.dep t X) ≤ P.dep t Y := by
  rw [dep, ← P.sub_push]
  exact P.sub_mono Y fun i => push_D_le t (f i)

variable [P.FiniteMass] {ℓ : ∀ i, Length (C i) ℝ} [∀ i, (ℓ i).Balanced]
  (H : P.Transfers ℓ (len P.cat))
include H

theorem raw_dep (t : ℝ) (f : ∀ i, Mor (X.rep i) (Y.rep i))
    (hf : (P.map X Y f).Epic) :
    (P.map X Y f).push (P.dep t X) = P.dep t Y := by
  have h := P.raw_dep_le t (X := X) (Y := Y) f
  refine (len_faithful P.cat).sb_eq h (le_antisymm ((len P.cat).sb_mono h) ?_)
  rw [← sub_nonpos, ← sub_self (len P.cat Y)]
  nth_rw 2 [← (len P.cat).rk_epic hf]
  rw [dep, dep, ← P.sub_push]
  exact le_of_tendsto_of_tendsto' ((H.sb _ _).sub (H.sb _ _)) ((H _).sub (H.rk _ _ _))
    fun i => coker_bound (ℓ i) t (f i)

theorem dep_le (t : ℝ) (f : Mor X Y) :
    f.push (P.dep t X) ≤ P.dep t Y := by
  obtain ⟨_, a, b, ha, e⟩ := P.roof f
  rw [← P.raw_dep H t a ha.epic, ← Mor.seq_push, e]
  exact P.raw_dep_le t b

theorem dep_epic (t : ℝ) {f : Mor X Y} (hf : f.Epic) :
    f.push (P.dep t X) = P.dep t Y := by
  obtain ⟨_, a, b, ha, e⟩ := P.roof f
  rw [← P.raw_dep H t a ha.epic, ← Mor.seq_push, e]
  exact P.raw_dep H t b (e ▸ ha.epic.seq hf)

theorem dep_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    P.dep (s + t) X = (P.dep t X).incl.push (P.dep s (P.dep t X).obj) := by
  let z := fun i => D t (X.rep i)
  change _ = (P.sub X z).incl.push (P.dep s (P.sub X z).obj)
  rw [← P.dep_epic H s (P.literalSubIso X z).hom_epic,
    ← Mor.seq_push, literalSubIso_incl, literalIncl, dep, dep, ← P.sub_push]
  exact P.sub_congr X fun i => D_add hs ht _

theorem ann_length (t : ℝ) (X : P.cat) :
    (len P.cat).sb (P.ann t X) + (len P.cat).sb (P.dep t X) = len P.cat X := by
  refine tendsto_nhds_unique ((H.sb _ _).add (H.sb _ _)) ((H X).congr fun i => ?_)
  rw [(ℓ i).sb_K, add_comm, (ℓ i).sb_D_add_h]

theorem ann_eq_top (t : ℝ) (X : P.cat) :
    P.ann t X = ⊤ ↔ P.dep t X = ⊥ := by
  rw [← (len_faithful P.cat).sb_eq_zero]
  have e := P.ann_length H t X
  constructor
  · intro h
    rw [h, Length.sb_top] at e
    exact add_eq_left.mp e
  · intro h
    apply (len_faithful P.cat).sb_eq le_top
    rw [Length.sb_top, ← e, h, add_zero]

theorem ann_iff (t : ℝ) (S : Sb X) :
    S ≤ P.ann t X ↔ P.dep t S.obj = ⊥ := by
  obtain ⟨s, rfl⟩ := P.sub_surjective X S
  let e := P.literalSubIso X s
  rw [← P.dep_epic H t e.hom_epic, ← e.hom.push_bot, e.hom_monic.push_injective.eq_iff,
      ← P.ann_eq_top H]
  have pull : (P.literalIncl X s).pull (P.ann t X) = P.ann t (P.literalSub X s) := by
    rw [literalIncl, ann, ← P.sub_pull]
    exact P.sub_congr _ fun i => pull_K t (s i).incl_monic
  rw [← pull, ← top_le_iff, ← Mor.push_le_iff, Mor.push_top, range_literalIncl]

end ULPlan

public theorem depthStepping [Serre.Available.{max u v}] : DepthStepping.{u,v} where
  exists_depths P _ ℓ hb H := by
    let : Depths P.cat := {
      D := P.dep
      K := P.ann
      push_D_le t _ _ f := P.dep_le H t f
      le_push_D t _ _ _ hf := (P.dep_epic H t hf).ge
      D_nonpos := by
        intro t ht X
        rw [← P.sub_top]
        exact P.sub_congr _ fun i => D_nonpos ht _
      D_add := fun hs ht _ => P.dep_add H hs ht
      le_K_iff t _ s := P.ann_iff H t s
    }
    refine ⟨inferInstance, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨fun X t => ?_⟩⟩
    exact add_right_cancel ((P.ann_length H t X).trans
      ((add_comm _ _).trans ((len P.cat).sb_D_add_h X t)).symm)

end OAI.NumberTheory.Langlands
