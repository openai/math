module

public import OAI.NumberTheory.ShaFiniteness.Cross.Bar

/-!
# Price rebate with pass deficiency
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.WC.Bundle
open OAI.NumberTheory.HeckeWeil.AR Stage Stage.Obj
variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound] {A B : W.Bundle} {f : A.obj ⟶ₒ B.obj}

theorem Integral.rebate_shortfall (hf : A.Integral B f)
    {X Y} (hx : A.Good X) (hy : B.Good Y)
    (s : Finset V) (d : ℝ) {P : ∀ v, (B.bar v d).Cut}
    (hp : ∀ v, (hf.barArrow v d).map (A.trace v d X) ⊔ B.trace v d Y ≤ P v) :
    A.price X + B.price Y +
      ∑ v ∈ s, wt v * gap (B.trace v d (f.map X ⊔ Y)) (P v) ≤
      A.price (X ⊓ f.comap Y) + B.price (f.map X ⊔ Y) := by
  obtain ⟨hc,hp'⟩ := hf.rational.grade hx hy
  have h := hf.rebate X Y s (fun v => gap (B.trace v d (f.map X ⊔ Y)) (P v))
    (fun v _ => ⟨_,d,hf.specialize v,by
      refine (gap_anti_right _ (hp v)).trans_eq ?_
      exact gap_of_ge ((hf.specialize v).pass_le X Y d)⟩)
  rwa [hx.price, hy.price, hc.price, hp'.price, WithBot.coe_zero, add_zero,
    ← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at h

theorem Integral.trace_pre_le (hf : A.Integral B f) (v d Y) :
    A.trace v d (f.comap Y) ≤ (hf.barArrow v d).comap (B.trace v d Y) := by
  rw [← Hom.gc]
  exact (hf.specialize v).bar_map_le d ((f.gc ..).mpr le_rfl)

end OAI.NumberTheory.ShaFiniteness.WC.Bundle
