module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Fold
public import OAI.NumberTheory.Langlands.HeckeLFunctions.OrdersDefs

/-! # Mobile panel -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms Filter

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {D : Display k}

/-- Arbitrarily deep folds by endomorphisms of the test realizing metered shifts
with identity routing. -/
def Mobile (X : D.Test) (F : Panel K b X.base.unop) (m : Metering K) (d : Deco X.base.unop) : Prop :=
  ∃ᶠ q in F.folds d, ∃ (f : X ⟶ X) (r : Shift K K b b),
    (baseMap f).unop = q.pull ∧ r.f = q.f ∧ r.toRoute = K.route (𝟙 _) ∧ r.Metered m m

variable {X : D.Test} {F : Panel K b X.base.unop} {m : Metering K} {d : Deco X.base.unop}

lemma Mobile.neBot (h : Mobile X F m d) : (F.folds d).NeBot :=
  ⟨fun e => by unfold Mobile at h; simp [e] at h⟩

lemma Mobile.pick (h : Mobile X F m d) {P : F.Fold d → Prop} (hp : ∀ᶠ q in F.folds d, P q) :
    ∃ (q : F.Fold d) (f : X ⟶ X) (r : Shift K K b b), P q ∧
      (baseMap f).unop = q.pull ∧ r.f = q.f ∧ r.toRoute = K.route (𝟙 _) ∧
      r.Metered m m ∧ F.Maps F r q.pull := by
  obtain ⟨q,⟨f,r,hf,hr,he,hm⟩,hp⟩ := (Frequently.and_eventually h hp).exists
  refine ⟨q,f,r,hp,hf,hr,he,hm,?_⟩
  unfold Panel.Maps
  rw [hr]
  ext
  exact q.map_cut _

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
