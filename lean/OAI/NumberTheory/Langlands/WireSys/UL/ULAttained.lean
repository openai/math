module

public import OAI.NumberTheory.Langlands.WireSys.UL
public import OAI.NumberTheory.Langlands.WireSys.Attained

/-!
# Attainment in rank ultraproducts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

open Filter Topology

namespace UL

variable {C : Ac} [Tensor C] {I : Type*} {U : UFrame I}
variable {S : I → WireSys C} {T : WireSys C} {X Y Z : C}
variable (Q : UL U S T)

@[simp] theorem cls_cyl12 (Z : C) (p : ∀ i, (S i).pred (X ⊗ₒ Y)) :
    Q.cls (fun i => (S i).ten.cyl12 Z (p i)) = T.ten.cyl12 Z (Q.cls p) := by
  simp only [TensorPP.cyl12, RankUL.cls_map, cls_cyl]

@[simp] theorem cls_cyl13 (Y : C) (p : ∀ i, (S i).pred (X ⊗ₒ Z)) :
    Q.cls (fun i => (S i).ten.cyl13 Y (p i)) = T.ten.cyl13 Y (Q.cls p) := by
  simp only [TensorPP.cyl13, RankUL.cls_map, cls_cyl12]

theorem tendsto_replicaDist (p : ∀ i, (S i).pred (X ⊗ₒ Y))
    (q : ∀ i, (S i).pred (X ⊗ₒ Z)) :
    Tendsto (fun i => (S i).replicaDist (p i) (q i)) U.f
      (𝓝 (T.replicaDist (Q.cls p) (Q.cls q))) := by
  rw [replicaDist, ← cls_cyl12, ← cls_cyl13]
  exact Q.tendsto_dist _ _

include Q in
/-- The quantitative estimate is preserved in any metrically complete rank
ultraproduct. Combine with RankUL completeness theorems. -/
theorem attained_of_complete [T.Complete] (ha : ∀ᶠ i in U.f, (S i).Attained) :
    T.Attained where
  descend {X Y} h z := by
    obtain ⟨p, rfl⟩ := Q.surj z
    have k (i : I) : ∃ x, (S i).Attained → 0 < (S i).mass Y →
        dist ((S i).ten.cyl Y x) (p i) * (S i).mass Y ≤ (S i).replicaDist (p i) (p i) := by
      by_cases a : (S i).Attained ∧ 0 < (S i).mass Y
      · obtain ⟨_, hy⟩ := a
        obtain ⟨x, hx⟩ := (S i).descend hy (p i)
        exact ⟨x, fun _ _ => hx⟩
      · exact ⟨⊥, fun h₁ h₂ => (a ⟨h₁, h₂⟩).elim⟩
    choose x hx using k
    refine ⟨Q.cls x, ?_⟩
    rw [← cls_cyl]
    apply le_of_tendsto_of_tendsto ((Q.tendsto_dist _ p).mul (Q.tendsto_mass Y))
      (Q.tendsto_replicaDist p p)
    exact (ha.and ((Q.tendsto_mass Y).eventually (lt_mem_nhds h))).mono
      fun i hi => hx i hi.1 hi.2

end UL
end OAI.NumberTheory.Langlands.WireSys
