module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Compatible

/-! # Compatible readings agree up to action -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World
open Wall AG Space Shape

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
variable {Y : Deck O σ} {D : Setting R} {r : Reading D O}
variable {F : FieldOver R.toGround} {C : Scene S F}

lemma transport
    {ct : Y.Activation r C} {P : Y.Spar}
    {d : D.Stone} {f₁ f₂ : C.Framed} {v₁ v₂}
    {a : S.Actor ⊤ F.ring} (h : a.Fits ct.q)
    (e : f₁.act ((C.clutch ct.scene).changeActor h) = f₂)
    (c : P.Connects (ct.pt d f₁ v₁) (ct.pt d f₂ v₂) (Actor.lower le_top a)) :
    ∃ h', (ct.root d f₁ v₁).act (Actor.map F.red a) h' = ct.root d f₂ v₂ := by
  refine ⟨by rw [← ct.hq]; exact h.map _, RootPt.ext ?_ ?_⟩
  · subst f₂
    rw [ct.badge,Scene.Framed.pilot_act ct.scene ct.hq]; rfl
  · have k := c.map F.red
    rw [ct.red,ct.red,← Actor.lower_map] at k
    obtain ⟨_,h⟩ := k.arr
    exact Y.spIncl_injective h

lemma Compatible.common {ct : Y.Activation r C} {P : Y.Spar}
    {X} {W : World C σ X} [MulAction R.JAll X]
    (c : W.Compatible ct P) (hw : W.Valid)
    (d : D.Stone)
    {x : X} {f₁ v₁ f₂ v₂} (h₁ : W.has f₁ v₁ x) (h₂ : W.has f₂ v₂ x) :
    ∃ a h, (ct.root d f₁ v₁).act a h = ct.root d f₂ v₂ := by
  obtain ⟨u,e⟩ := Scene.Framed.exists_act ((hw.eq h₁).symm.trans (hw.eq h₂))
  obtain ⟨a,h,rfl⟩ := (C.clutch ct.scene).changeActor_surj u
  exact ⟨_,transport h e (c d h₁ h₂ h e)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World
