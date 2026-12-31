module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.RotorTack
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain

/-!
# Staggering yaw across a fan
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keel

open _root_.CategoryTheory DG PIT

abbrev file (G : Graph) := G.box (relief fun y : ℚ => 0 ≤ y)

def stepFee (ε : ℚ) : ℕ → ℚ → ℚ
  | 2, y => y
  | n, y => y + (2 - n : ℚ) * ε

theorem stepFee_eq (ε : ℚ) (n : ℕ) (y) :
    stepFee ε n y = y + (2 - n : ℚ) * ε := by
  unfold stepFee; split
  · simp
  rfl

theorem stepFee_step (ε : ℚ) (n : ℕ) (y) :
    stepFee ε n y - stepFee ε (n + 1) y = ε := by
  rw [stepFee_eq, stepFee_eq]; push_cast; ring

theorem stepFee_sub (ε : ℚ) (n : ℕ) (y z) :
    stepFee ε n y - stepFee ε n z = y - z := by
  rw [stepFee_eq, stepFee_eq, add_sub_add_right_eq_sub]

variable {D : Type} [AddCommGroup D] (G : Graph) (eff : D → Prop)

def march {ε : ℚ} (h : 0 ≤ ε) (v : ℚ →+ D) (a : ∀ y, 0 ≤ y → eff (v y)) :
    (yard.box (file G)).Map (G.box (relief eff)) where
  obj p := (p.2.1, v (stepFee ε p.1 p.2.2))
  map e := match e with
    | .horizontal (G := .(yard)) (H := .(file G)) (.step n) (_, y) =>
      .vertical _ ⟨by rw [← map_sub, stepFee_step]; exact a _ h⟩
    | .vertical (G := .(yard)) (H := .(file G)) _ (.horizontal e _) => .horizontal e _
    | .vertical (G := .(yard)) (H := .(file G)) _ (.vertical _ e) =>
      .vertical _ ⟨by rw [← map_sub, stepFee_sub]; exact a _ e.down⟩

variable {G eff} {C : Type*} [Category* C]

theorem march_quiet (x : (G.box (relief eff)).Rep C)
    (q : x.Quiet)
    (comm : ∀ i {y z₁ z₂ w} (a : (relief eff).edge y z₁) (b : (relief eff).edge z₁ w)
        (c : (relief eff).edge y z₂) (d : (relief eff).edge z₂ w),
        x.map (.vertical i a) ≫ x.map (.vertical i b) =
        x.map (.vertical i c) ≫ x.map (.vertical i d))
    {ε : ℚ} (h : 0 ≤ ε) (v : ℚ →+ D) (a : ∀ y, 0 ≤ y → eff (v y)) :
    (x.pre (march G eff h v a)).Quiet := by
  rintro _ _ _ _ ⟨_⟩ e
  cases e
  · exact (q _ _).symm
  · exact comm _ _ _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Keel
