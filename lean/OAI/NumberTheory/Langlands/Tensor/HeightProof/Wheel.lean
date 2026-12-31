module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Discrete smoothing

Uniform noise z on a zonotope parametrized by a cube grid with
directions D. In each direction we have a path sum rule, used
for two estimates on averages:

* gap lower bound by endpoint distances
* discrepancy between two kinds of translations by that direction
  (microscopic vs rare macroscopic), by telescoping on paths
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open Finset
open scoped BigOperators Classical

variable {X ι κ : Type}

theorem avg_prod [Fintype ι] [Fintype κ] (f : ι × κ → ℝ) :
    𝔼 p, f p = 𝔼 i, 𝔼 j, f (i,j) := by simpa using expect_product univ univ f

theorem avg_le [Fintype ι] [Nonempty ι] {f : ι → ℝ} {c : ℝ} (hf : ∀ i, f i ≤ c) :
    𝔼 i, f i ≤ c := by
  exact (expect_le_expect (fun i _ => hf i)).trans (Fintype.expect_const c).le

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

def micro (J : ℕ) (w : X) : X := (J:ℝ)⁻¹ • w

def radius (D : Finset X) (L : ℕ) : ℝ := L * ∑ w ∈ D, ‖w‖

structure Wheel (D : Finset X) (L J : ℕ) where
  Ω : Type
  [finite : Fintype Ω]
  [inh : Nonempty Ω]
  z : Ω → X
  norm (i) : ‖z i‖ ≤ radius D L
  path {w} : w ∈ D → ∀ f : X → ℝ, ∀ {c},
    (∀ x, ‖x‖ ≤ radius D L → ‖x + (L:ℝ) • w‖ ≤ radius D L →
      ∑ n ∈ range (L*J), f (x + n • micro J w) ≤ c) →
    (L:ℝ) * J * (𝔼 i, f (z i)) ≤ c

attribute [instance] Wheel.finite Wheel.inh

omit [NormedSpace ℝ X] in
theorem radius_nonneg (D : Finset X) (L : ℕ) : 0 ≤ radius D L :=
  mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)

variable {J : ℕ}

theorem micro_norm {k n : ℕ} (hJ : 0 < J) (hn : n ≤ k*J) (w : X) :
    ‖n • micro J w‖ ≤ k * ‖w‖ := by
  rw [micro, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    norm_smul,Real.norm_of_nonneg (by positivity),← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hn)) (by positivity)

theorem micro_end (hJ : 0 < J) (w : X) (k : ℕ) :
    (k*J) • micro J w = (k:ℝ) • w := by
  rw [micro, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_mul,
    mul_inv_cancel_right₀ (by positivity)]

theorem exists_wheel (D : Finset X) {L} (hL : 0 < L) (hJ : 0 < J) :
    Nonempty (Wheel D L J) := by
  induction D using Finset.induction_on with
  | empty =>
    exact ⟨⟨Unit,fun _ => 0,by simp [radius],by simp⟩⟩
  | @insert w D hw ih =>
    obtain ⟨W⟩ := ih
    have : Nonempty (Fin (L*J)) := Fin.pos_iff_nonempty.mp (by positivity)
    let t (n : ℕ) := n • micro J w
    have bound {y} (hy : ‖y‖ ≤ radius D L) (n : ℕ) (hn : n ≤ L*J) :
        ‖y + t n‖ ≤ radius (insert w D) L :=
      (norm_add_le ..).trans ((add_le_add hy (micro_norm hJ hn w)).trans
        (by simp [radius,hw,mul_add,add_comm]))
    refine ⟨⟨W.Ω × Fin (L*J),fun p => W.z p.1 + t p.2,
      fun p => bound (W.norm _) _ p.2.isLt.le, ?_⟩⟩
    intro v hv f c hf
    rw [avg_prod]
    rcases mem_insert.mp hv with rfl|hv
    · rw [mul_expect]
      apply avg_le
      intro i
      have k := hf (W.z i)
        (by simpa [t] using bound (W.norm i) 0 (Nat.zero_le _))
        (by simpa [t,micro_end hJ] using bound (W.norm i) _ le_rfl)
      rw [← Fin.sum_univ_eq_sum_range, ← card_smul_expect,
        card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul] at k
      exact k
    · rw [expect_comm,mul_expect]
      refine avg_le fun n => W.path hv (fun x => f (x + t n)) ?_
      intro x hx hx'
      have endpt := bound hx' _ n.isLt.le
      rw [add_right_comm] at endpt
      simpa only [add_right_comm x _ (t n)] using hf _ (bound hx _ n.isLt.le) endpt

variable {L : ℕ} {D : Finset X}

theorem Wheel.distance (W : Wheel D L J) (hJ : 0 < J)
    {Y : Type} [PseudoMetricSpace Y] (g : X → Y) {w} (hw : w ∈ D) {c : ℝ}
    (hg : ∀ x, ‖x‖ ≤ radius D L → ‖x + (L:ℝ) • w‖ ≤ radius D L →
      c ≤ dist (g x) (g (x + (L:ℝ) • w))) :
    c ≤ (L:ℝ) * J * (𝔼 i, dist (g (W.z i)) (g (W.z i + micro J w))) := by
  rw [← neg_le_neg_iff, ← mul_neg, ← expect_neg_distrib]
  refine W.path hw (fun x => -dist (g x) (g (x + micro J w))) (fun x hx hx' => ?_)
  rw [sum_neg_distrib,neg_le_neg_iff]
  apply (hg x hx hx').trans
  simpa only [zero_smul,add_zero,micro_end hJ,add_smul,one_smul,← add_assoc]
    using dist_le_range_sum_dist (fun n => g (x + n • micro J w)) (L*J)

/-- Rare step/sample, one designated point. -/
def rare (k : ℕ) (w : X) {m : ℕ} [NeZero m] (i : Fin m) : X :=
  if i = 0 then (k:ℝ) • w else 0

variable [NeZero J]

theorem Wheel.discrepancy (W : Wheel D L J) {w} (hw : w ∈ D)
    (k : ℕ) [NeZero k] (f : X → ℝ) {B : ℝ}
    (hf : ∀ x, ‖x‖ ≤ radius D L → ∀ y : X, ‖y‖ ≤ k * ‖w‖ →
      |f (x+y) - f x| ≤ B) :
    (L:ℝ) * J * ((𝔼 i, f (W.z i + micro J w)) -
      𝔼 p : W.Ω × Fin (k*J), f (W.z p.1 + rare k w p.2)) ≤ 2*B := by
  let v := micro J w
  let F (x) := 𝔼 i : Fin (k*J), f (x + i.val • v)
  have telesc (x) : F (x+v) - F x =
      𝔼 i : Fin (k*J), (f (x + rare k w i) - f x) := by
    have lhs : ∑ i : Fin (k*J), (f (x + v + i.val • v) - f (x + i.val • v)) =
        f (x + (k:ℝ) • w) - f x := by
      rw [Fin.sum_univ_eq_sum_range (fun i => f (x+v+i•v) - f (x+i•v))]
      simpa only [v, succ_nsmul',zero_smul,add_zero,← add_assoc,micro_end (NeZero.pos _)]
        using sum_range_sub (fun i => f (x + i • v)) (k*J)
    unfold F
    rw [← expect_sub_distrib,Fintype.expect_eq_sum_div_card,
      Fintype.expect_eq_sum_div_card,lhs,
      sum_eq_single_of_mem 0 (mem_univ _) (fun i _ h => by simp [rare,h])]
    simp [rare]
  let G (x) := f x - F x
  have step (x) : f (x+micro J w) - (𝔼 i : Fin (k*J), f (x+rare k w i)) =
      G (x+micro J w) - G x := by
    have h := telesc x
    rw [expect_sub_distrib,Fintype.expect_const] at h
    change f (x+v) - _ = (f (x+v) - F (x+v)) - (f x - F x)
    linarith
  have bound (x) (hx : ‖x‖ ≤ radius D L) : |G x| ≤ B := by
    rw [show G x = 𝔼 i : Fin (k*J), (f x - f (x + i.val • v))
      from by rw [expect_sub_distrib,Fintype.expect_const]]
    apply abs_le.mpr
    have nn (i : Fin (k*J)) := abs_le.mp (hf x hx (i.val • v)
      (micro_norm (NeZero.pos _) i.isLt.le w))
    constructor
    · rw [neg_le,← expect_neg_distrib]
      exact avg_le (fun i => by linarith [(nn i).2])
    · exact avg_le (fun i => by linarith [(nn i).1])
  rw [avg_prod,← expect_sub_distrib]
  simp_rw [step]
  refine W.path hw (fun x => G (x+micro J w) - G x) (fun x hx hx' => ?_)
  have h := sum_range_sub (fun i => G (x+i • micro J w)) (L*J)
  simp only [zero_smul,add_zero,micro_end (NeZero.pos _),add_smul,one_smul,← add_assoc] at h
  rw [h]
  linarith [(abs_le.mp (bound _ hx')).2,(abs_le.mp (bound _ hx)).1]

end OAI.NumberTheory.Langlands.Tensor.HeightProof
