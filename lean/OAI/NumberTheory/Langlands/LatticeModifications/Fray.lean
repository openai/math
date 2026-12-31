module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrownSunray
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Formula
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Market

/-!
# Radius for the bare aperture

Uniform lift bound pays perturbed principal widths **in the dial**.
This gives a radius at the unit coordinate, independent of face size,
skinny widths of individual colors, etc.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Wall

namespace Fabric

variable {n : ℕ} {E I : Type} [Fintype I]

def lines (P : I → Profile n E) : ℝ :=
  ∑ j : ((i : I) × (P i).Panel), principalWidth j.2

lemma lines_nonneg (P : I → Profile n E) : 0 ≤ lines P :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

def radius (P : I → Profile n E) (M : ℝ) : ℝ :=
  (1 + |M| + 4 * lines P * |M|)⁻¹

lemma radius_pos (P : I → Profile n E) (M : ℝ) : 0 < radius P M := by
  have := lines_nonneg P
  unfold radius
  positivity

end Fabric

namespace Wall.Dial

open Fabric

variable {R : Roster} {S : Shape R}
    {σ : Type} {d : Dial S σ} {M : ℝ}


lemma Basis.fray (h : d.Basis M) :
    ∃ u, d.Lifts u ∧ ∀ j k, |radius S.profile M * u j k| ≤ 1 := by
  choose u hu bu using h
  refine ⟨u, fun j => ?_, ?_⟩
  · rw [hu]
    ext i
    simp [Regalia.kronecker, Pi.single_apply]
  intro j k
  rw [abs_mul, abs_of_pos (radius_pos ..)]
  have := lines_nonneg S.profile
  unfold radius
  rw [inv_mul_le_iff₀ (by positivity), mul_one]
  exact ((bu j k).trans (le_abs_self _)).trans ((le_add_of_nonneg_left zero_le_one).trans
    (le_add_of_nonneg_right (by positivity)))

lemma Basis.backs (h : d.Basis M) (v : d.Valid) {κ : ℝ} (hκ : 1 / 4 ≤ κ) :
    S.Backs κ (d.width 1) (radius S.profile M) := by
  choose u hu bu using h
  let r := radius S.profile M
  have rp : 0 < r := radius_pos ..
  have lp := lines_nonneg S.profile
  have kp : 0 < κ := (by norm_num : (0:ℝ) < 1 / 4).trans_le hκ
  let t := ∑ j, S.principal j • u j
  have wt : d.width t = S.principal := by
    ext i
    simp [t, hu, Pi.single_apply]
  have bound (k : σ) : t k ≤ lines S.profile * |M| := by
    rw [lines, Finset.sum_mul, show t k = ∑ j, S.principal j * u j k by
      simp [t, Finset.sum_apply]]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left
        (((le_abs_self _).trans (bu j k)).trans (le_abs_self _)) (Nat.cast_nonneg _)


  have pos (k : σ) : 0 < (1 - (r / κ) • t) k := by
    change 0 < 1 - (r / κ) * t k
    rw [sub_pos]
    calc
      _ ≤ (r / (1 / 4)) * (lines S.profile * |M|) := by
        exact (mul_le_mul_of_nonneg_left (bound _) (by positivity)).trans
          (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left rp.le (by norm_num) hκ) (by positivity))
      _ = r * (4 * lines S.profile * |M|) := by ring
      _ < 1 := by
        unfold r radius
        rw [inv_mul_lt_iff₀ (by positivity), mul_one]
        exact lt_add_of_pos_left _ (by positivity)
  refine ⟨rp.le, ?_⟩
  rw [← wt, ← map_smul, ← map_sub]
  apply v.valide (fun k => (pos k).le)
  intro h
  exact (pos v.nonempty.some).ne' (congrFun h _)

end Wall.Dial
end OAI.NumberTheory.Langlands.LatticeModifications
