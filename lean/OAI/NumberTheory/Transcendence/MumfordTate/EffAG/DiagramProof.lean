module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.DiagramAPI
import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.GoalOf
import OAI.NumberTheory.Transcendence.Eff.Finite
import OAI.NumberTheory.Transcendence.Eff.MoreTools

/-! # Enumeration of finite diagrams -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.Effective.DiagramProof

variable [SchAPI]

lemma diagrams : GoalOf @AGBasic.diagrams := by
  eff_intro' R J
  eff_enum fun p : (Σ X : J → DSch R,
      {f : ∀ i j, (i ⟶ j) → ((X i).obj ⟶ (X j).obj) //
       (∀ i, f _ _ (𝟙 i) = 𝟙 _) ∧
       (∀ i j k (g : i ⟶ j) (h : j ⟶ k), f i k (g ≫ h) = f i j g ≫ f j k h)}) =>
    displayDiagram ⟨fun i => (p.1 i).obj, @p.2.1, p.2.2.1, @p.2.2.2⟩
  · exact fun X => ⟨⟨fun i => display (X.obj.obj i),
      @X.obj.map, X.obj.map_id, @X.obj.map_comp⟩, rfl⟩
  · eff
  · eff

lemma cartNat : GoalOf @AGBasic.cartNat := by
  eff_intro' R S J F G u
  eff_split
  · eff_enum fun p :
        {a : ∀ i, Cart u (F.obj i) (G.obj i) //
         ∀ i j (g : i ⟶ j), (a i).Comm (a j) (F.map g) (G.map g)} =>
      CartNat.mk p.1 @p.2
    · exact fun a => ⟨⟨a.app, @a.comm⟩, rfl⟩
    · eff
    · eff
  · eff_intro a b
    rw [CartNat.ext_iff]
    eff

public lemma assemblyStep [CatAPI] : AGBasic :=
  ⟨inferInstance, inferInstance, diagrams, cartNat⟩

end OAI.NumberTheory.Transcendence.Effective.DiagramProof
