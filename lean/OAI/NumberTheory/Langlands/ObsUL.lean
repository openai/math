module

public import OAI.NumberTheory.Langlands.Obs.Relation
public import OAI.NumberTheory.Langlands.RankUL
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Ultraproduct of observations
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open Filter Topology

variable {C : Ac} {I : Type*} {U : UFrame I} {X : C}

namespace SpMap

variable {S T : I → PP C} {L : ∀ i, (S i).Length ℝ} {M : ∀ i, (T i).Length ℝ}
variable {A B : RankPP C ℝ} (Q : RankUL U L A) (R : RankUL U M B)
variable (o : ∀ i, SpMap (S i).toRawPP (T i).toRawPP)
variable {k : I → ℝ} {s : ℝ} (hs : 0 ≤ s) (hk : Tendsto k U.f (𝓝 s))
    (ho : ∀ i, (o i).Scales (L i) (M i) (k i))

include hs hk ho in
theorem isRel_ul :
    Obs.IsRel A B s (fun p q => ∃ x, Q.cls x = p ∧ R.cls (fun i => (o i).sp (x i)) = q) := by
  have h {X} (x : ∀ i, (S i).pred X) :
      B.len (R.cls (fun i => (o i).sp (x i))) = s * A.len (Q.cls x) := by
    apply tendsto_nhds_unique (R.tendsto_len _)
    exact (hk.mul (Q.tendsto_len x)).congr fun i => (ho i (x i)).symm
  refine ⟨hs, ⟨fun _ => ⊥, by simp⟩, ⟨fun _ => ⊤, by simp⟩, ?_, ?_⟩
  · rintro _ _ _ ⟨x,rfl,rfl⟩
    exact h x
  · rintro _ _ f _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩
    rw [← Q.cls_map, ← Q.cls_sup, ← h, ← R.cls_map, ← R.cls_sup]
    exact B.strict.mono (R.cls_le (Eventually.of_forall fun i =>
      sup_le ((o i).inc f le_sup_left) ((o i).mono le_sup_right)))

/-- Rank ultraproduct of observations, generalized to inputs with a specified
length rather than a strict rank. -/
noncomputable def ul : Obs A B :=
  (isRel_ul Q R o hs hk ho).obs (fun _ p => by
    obtain ⟨x,rfl⟩ := Q.surj p
    exact ⟨_,x,rfl,rfl⟩)

@[simp] theorem ul_cls (x : ∀ i, (S i).pred X) :
    (ul Q R o hs hk ho).sp (Q.cls x) = R.cls (fun i => (o i).sp (x i)) :=
  (isRel_ul Q R o hs hk ho).obs_eq _ ⟨x,rfl,rfl⟩

@[simp] theorem ul_scale : (ul Q R o hs hk ho).scale = s := rfl

end SpMap

namespace Obs

variable {S T : I → RankPP C ℝ} {A B : RankPP C ℝ}
variable (Q : RankPP.UL U S A) (R : RankPP.UL U T B)
variable (o : ∀ i, Obs (S i) (T i))
variable {s : ℝ} (h : Tendsto (fun i => (o i).scale) U.f (𝓝 s))

/-- Rank ultraproduct of observations. -/
noncomputable def ul : Obs A B :=
  SpMap.ul Q R (fun i => (o i).toSpMap)
    (ge_of_tendsto' h (fun i => (o i).nonneg)) h (fun i => (o i).scales)

@[simp] theorem ul_cls (x : ∀ i, (S i).pred X) :
    (ul Q R o h).sp (Q.cls x) = R.cls (fun i => (o i).sp (x i)) :=
  SpMap.ul_cls ..

@[simp] theorem ul_scale : (ul Q R o h).scale = s := rfl

end Obs
end OAI.NumberTheory.Langlands
