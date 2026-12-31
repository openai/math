module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Azimuth.Bins
import OAI.NumberTheory.Langlands.FinLaw.Stability

/-!
# Carry entropy
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

namespace Azimuth
open FinLaw Real

variable {A B C D : Type} [Finite A] [Nonempty A]

private lemma cost [Finite D] [Nonempty D] (f : A → B) (g : A → C) (c : A → D)
    (h : ∀ x y, g x = g y → c x = c y → f x = f y) :
    (unif A).condEntropy f g ≤ log (Nat.card D) := by
  refine (condEntropy_pair_ge _ _ _ c).trans ?_
  have hr : (unif A).Refines (fun x => (g x, c x)) f :=
    fun x _ y _ e => h x y (Prod.mk.inj e).1 (Prod.mk.inj e).2
  rw [(condEntropy_eq_zero_iff ..).mpr hr, zero_add]
  exact entropy_le_log_card ..

private lemma cost₂ [Finite D] [Nonempty D] {w : ℝ} (hw : 0 ≤ w)
    (f : A → B) (g : A → C) (c : A → D)
    (h : ∀ x y, c x = c y → (f x = f y ↔ g x = g y)) :
    fuzz w f g ≤ 2 * √(volumeRate w D) := by
  rw [fuzz,two_mul,volumeRate]
  gcongr
  · exact cost _ _ _ fun x y e h' => (h x y h').mpr e
  · exact cost _ _ _ fun x y e h' => (h x y h').mp e

variable {n b : ℕ} (p : Azimuth n) {w : ℝ}

lemma carry_fuzz (hb : b ≤ n) (hw : 0 ≤ w) (g : A → C) (t : C → Loop n) :
    fuzz w (Prod.map g (p.bin b)) (fun x => (g x.1, p.bin b (x.2 * t (g x.1)))) ≤
      2 * √(volumeRate w Bool) := by
  choose c hc using fun x : A × Loop n => p.carry hb x.2 (t (g x.1))
  apply cost₂ hw _ _ c
  intro x y e
  change ((g x.1, p.bin b x.2) = (g y.1, p.bin b y.2)) ↔ _
  rw [hc,hc,e]
  by_cases h : g x.1 = g y.1 <;> simp [h]

lemma bin_fuzz (hb : b ≤ n) (hw : 0 ≤ w) :
    fuzz w (p.bin b) (fun x => x) ≤ 2 * √(volumeRate w (Fin (2^(n-b)))) := by
  apply cost₂ hw _ _ (fun x => (p.layout hb x).2)
  intro x y e
  rw [bin_layout _ hb, bin_layout _ hb]
  exact ⟨fun h => (p.layout hb).injective (Prod.ext h e), by rintro rfl; rfl⟩

end Azimuth
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
