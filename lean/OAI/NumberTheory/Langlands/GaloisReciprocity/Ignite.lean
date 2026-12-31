module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.PriceAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bell
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gas
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps

/-!
# Shear fees and seed price
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open EN Fwd Physics

variable {S : Static} {A B D E : Alphabet} {C : Climate S}

namespace Rack

theorem pairing_run_symm (R : Rack) (g : A.Gate B) (x : R.Flag A) (y : R.Flag B) :
    pairing x (R.run g.symm.port y) = pairing (R.run g.port x) y := by
  rw [← R.pairing_run g.port x, ← run_trans, Port.port_symm_trans, run_refl]

end Rack

namespace Climate.Valid

variable (h : C.Valid)
include h

/-- Static hot reading after a relabeling. -/
theorem read_fee (W : Type) (g : (A.prod B).Gate (A.prod B))
    (x : State C.G A) (z : State C.G B) :
    pairing (gas W C (x ⊗ₑ z)) (C.tag ((Port.right A B).trans g.symm.port) (temp W)) =
      plain W C .low z - temp W ^ 2 * fee g x z := by
  have e : C.tag (.right A B) (temp W) =
      gas W C ((0 : State C.G A) ⊗ₑ anchor C.G B 1) := by
    rw [h.gas_tens, h.gas_zero, Screen.zero_adjoin, h.gas_anchor, one_mul]
    rfl
  rw [tag_trans, S.pairing_run_symm, ← h.gas_push, e, h.pairing_gas, fee, h.plain_low_eq]
  ring

/-- The complementary cold reading. -/
theorem read_fee_complement (W : Type) (g : (A.prod B).Gate (A.prod B))
    (x : State C.G A) (z : State C.G B) :
    -plain W C .low x - temp W ^ 2 * fee g x z ≤
      pairing (gas W C (x ⊗ₑ z)) (C.tag ((Port.left A B).trans g.symm.port) (-temp W)) := by
  let t := temp W
  have e : C.tag ((Port.left A B).trans g.symm.port) (-t) =
      C.thermal (A.prod B) (-t) + C.tag ((Port.right A B).trans g.symm.port) t := by
    rw [tag_trans, h.tag_cancel_joint (Port.apart A B), Rack.run_add, neg_neg, tag_trans]
    congr 1
    have : (Port.apart A B).pair = .refl _ := rfl
    rw [this, tag_refl, h.run_thermal_gate]
  rw [e]
  refine le_trans ?_ (S.pairing_add_right_ge ..)
  rw [h.read_fee, h.pairing_gas_thermal, lon_tens, h.plain_low_eq, h.plain_low_eq]
  unfold t
  exact le_of_eq (by ring)

variable (X : Screen S) {W : Type} [Finite W] [CommRing W]
variable {υ : Type} [Fintype υ] (p : Port (GroupLab W υ) A)

private theorem seed_calc (x : State C.G (GroupLab W υ)) (z : State C.G (WordLab W))
    (r : υ → W) :
    price C p .low X (X.run p (X.play (gas W C x))) z r =
      X.rank * (temp W ^ 2 * fee (shear (.ofFinite W) ⟨fun a ↦ r ⬝ᵥ a, trivial⟩) x z) := by
  let g : ((GroupLab W υ).prod (WordLab W)).Gate _ :=
    shear (.ofFinite W) ⟨fun a ↦ r ⬝ᵥ a, trivial⟩
  have read : pivot C (.refl _) .low r =
      C.tag ((Port.right _ _).trans g.symm.port) (temp W) :=
    h.tag_eq_hot (temp_nonneg _) fun _ _ ↦ Iff.rfl
  have feed :
      X.adjoin (X.run p (X.play (gas W C x))) (gas W C z) =
      X.run (p.prod (.refl _)) (X.play (gas W C (x ⊗ₑ z))) := by
    rw [h.gas_tens, Screen.play_adjoin, Screen.run_prod_adjoin, Rack.run_refl]
  have ep := pivot_trans C (.refl _) p .low r
  rw [Port.refl_trans] at ep
  rw [price, feed, ep, Screen.play_run, ← Score2.pairing_eq, Rack.pairing_run,
    Screen.pairing_play, read, h.read_fee]
  dsimp [g]
  ring

private theorem reset_fee (g : (A.prod B).Gate (A.prod B))
    (hg : ∀ a, (g a).1 = a.1) (z : State C.G B)
    {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    fee g (anchor C.G A t) (warm z (-u)) ≤ 2 * dist z 0 ^ 2 / t := by
  have := h.cone
  have d : dist ((0 : State C.G A) ⊗ₑ z) 0 = dist z 0 := by
    simpa using dist_tens_tens_left (0 : State C.G A) z 0
  rw [← fee_warm _ _ _ (-t), warm_anchor, add_neg_cancel, anchor_zero,
    warm_warm, ← neg_add]
  refine (fee_cool g _ _ hg (by linarith : 0 < u+t)).trans ?_
  have d2 : dist ((0 : State C.G A) ⊗ₑ z) (push g (0 ⊗ₑ z)) ≤ 2 * dist z 0 := by
    refine (dist_triangle _ 0 _).trans ?_
    rw [dist_comm 0, dist_push_zero, d, two_mul]
  calc
    _ ≤ (2 * dist z 0)^2 / (2*t) := by
      apply div_le_div₀ (sq_nonneg _) _ (by positivity) (by linarith)
      exact pow_le_pow_left₀ dist_nonneg d2 _
    _ = _ := by field_simp

theorem price_seed (z : State C.G (WordLab W)) (r : υ → W)
    {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    price C p .low X (X.play (C.tag p (t * temp W))) (warm z (-u)) r
      ≤ X.rank * (2 * dist (gas W C z) 0 ^ 2 / t) := by
  rw [Climate.tag, ← h.gas_anchor, Screen.play_run, h.seed_calc]
  refine mul_le_mul_of_nonneg_left ?_ X.rank_nonneg
  rw [h.dist_gas_zero, mul_pow, mul_left_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h.reset_fee _ (fun _ ↦ rfl) z ht hu) (sq_nonneg _)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid
