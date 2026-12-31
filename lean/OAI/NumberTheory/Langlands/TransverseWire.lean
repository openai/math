module

public import OAI.NumberTheory.Langlands.Transverse.Balance
public import OAI.NumberTheory.Langlands.WireTransverse

/-!
# Strong projection implies ordinary transverse projection
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open Transverse

variable {C : Ac.{0}} [Tensor C] {X : C}

namespace WireSys

theorem eval_mass (S : WireSys C) : Eval S.mass S.ten S.len :=
  ⟨fun _ _ _ h => rk_mono h, fun _ _ _ => S.len_cyl _ _⟩

theorem scale_len (S : WireSys C) : scale S.len = 1 := S.len_unit

theorem Flat.balanced {S : WireSys C} {p : S.pred X} (hp : S.Flat p) :
    Balanced S.mass S.ten S.len p (rk p) 0 := by
  intro B U
  rw [zero_mul, add_zero, S.eval_mass.rect_comm, mul_comm _ (rk p)]
  exact (hp U).le

end WireSys

namespace Transverse

variable {r : C → ℝ}

theorem Projects.image_flat {W Z : C} {f : Mor (X ⊗ₒ W) Z} {y ε : ℝ}
    (hf : Projects r f y ε)
    {S : WireSys C} (hs : S.mass = r) {p : S.pred X} (hp : S.Flat p) :
    (min (rk p) y - ε) * r W ≤ rk (S.map f (S.ten.cyl W p)) := by
  subst r
  have hd : S.len p = scale S.len * rk p := by rw [S.scale_len, one_mul, S.rk_eq]
  have h := hf.image_balanced S.eval_mass hd hp.balanced
  rw [S.scale_len, one_mul] at h
  exact h

theorem Approx.universal (h : Approx r) : UniversalApproxTransverse r := by
  intro X Y w ε hw hε
  obtain ⟨W, f, hw', hf⟩ := h X Y w ε hw hε
  subst w
  exact ⟨W, f, rfl, fun _ hs _ hp => hf.image_flat hs hp⟩

theorem Strong.universal (h : Strong r) : UniversalTransverse r := by
  refine ⟨h.all_sizes, fun X Y => ?_⟩
  obtain ⟨W, f, hw, hf⟩ := h.project X Y
  refine ⟨W, f, hw, fun S hs p hp => le_antisymm ?_ ?_⟩
  · subst r
    refine le_min ?_ ?_
    · have h₁ := S.eval_mass.map_le f (S.ten.cyl W p)
      rw [S.eval_mass.cyl, hw, mul_one] at h₁
      exact h₁
    · simpa only [S.mass_tensor, hw, mul_one] using
        S.rk_le_mass (S.map f (S.ten.cyl W p))
  · simpa only [hw, sub_zero, mul_one] using hf.image_flat hs hp

end Transverse
end OAI.NumberTheory.Langlands
