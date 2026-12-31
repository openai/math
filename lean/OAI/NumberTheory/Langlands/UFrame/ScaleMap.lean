module

public import OAI.NumberTheory.Langlands.UFrame.Scale
public import OAI.NumberTheory.Langlands.ULPlan.SeqRep
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.ULPlan.Family

/-!
# Mapping between scaled limit categories
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.UFrame

open Filter Topology

variable {J : Type} [Serre.Available.{0}] (U : UFrame J) (k : J → ℝ) (hk : ∀ i, 0 < k i)
  {C D : J → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [∀ i, Abel (D i)] [∀ i, Measured (D i)]

local notation "P" => U.rankScale k hk C
local notation "Q" => U.rankScale k hk D

theorem rankScale_arrow {X Y : (P).cat} {A : Mor X Y} {x y : ∀ i, C i}
    {a : ∀ i, Mor (x i) (y i)} (h : (P).seqRep.Arrow A a) :
    Tendsto (fun i => k i * (len (C i)).rk (a i)) U.f (𝓝 ((len (P).cat).rk A)) := by
  cases h
  exact U.rankScale_rk k hk C _ _ _

structure ScaleMap (F : ∀ i, AF (C i) (D i)) where
  af : AF (P).cat (Q).cat
  thread : (P).seqRep.Thread (Q).seqRep af F
  scales : af.Scales 1

noncomputable opaque scaleMap (F : ∀ i, AF (C i) (D i)) (h : ∀ i, (F i).Scales 1) :
    U.ScaleMap k hk F := by
  have ok : (P).PassFamily (Q) id F := by
    apply ULPlan.pass_family _ _ _ _ tendsto_id
    · intro x hx
      obtain ⟨b, hb⟩ := (U.rankScale_ok k hk C x).mp hx
      rw [rankScale_ok]
      refine ⟨b, hb.mono fun i hi => ?_⟩
      rw [(h i).len_eq]; exact hi
    · exact Eventually.of_forall fun i => (h i).exact
    · exact Eventually.of_forall fun i X => by
        rw [rankScale_weight, rankScale_weight, (h i).len_eq]
        rfl
  refine ⟨(P).sendFamily (Q) id F ok, ⟨?_, ?_⟩, (P).send_scales (Q) _ ok⟩
  · rintro X _ ⟨⟩; exact .rep
  · rintro X Y _ _ _ _ ⟨a⟩
    change (Q).seqRep.Arrow (((P).sendFamily (Q) id F ok).map ((P).map X Y a)) _
    erw [ULPlan.sendFamily_map]
    exact .image _

end OAI.NumberTheory.Langlands.UFrame
