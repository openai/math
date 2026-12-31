module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Pulse
public import OAI.NumberTheory.Langlands.BTProduct

/-!
# Transmission from literal tests to one aggregate contact test

Depths here are in log units. We will show that if a barrier dominates
literal tests to high enough depth, then it dominates (up to shift) an
aggregate test, with passive response accumulating all contacts against
a fixed label.

The active point in the aggregate test can be any of the *probes*:
deeper points beyond the literal active point; we need that joining
them nearly recovers this point, in a scalar floor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

variable {G : Type*}

/-- One fund per label: paid rate as a function of score. -/
structure Funds (L A : ℝ) (b : G → ℝ → ℝ) : Prop where
  speed (j) : Speed L (b j)
  nonneg (j x) : 0 ≤ b j x
  le (j x) : b j x ≤ A

variable [Fintype G]

/-- Total fund payout. -/
def receipt (b : G → ℝ → ℝ) (δ : G → ℝ) (x : ℝ) :=
  ∑ j, δ j * b j x

variable {X : Type*} [Lattice X] [Ranked X] [BT X]
         {Y : Type*} [Lattice Y] [Ranked Y] [BT Y]
         {Z : Type*} [Lattice Z] [Ranked Z] [BT Z]

/-- Literal tests dominated by `z` through log depth `H`. -/
def Screens (P : BT.Product X Y Z) (o : X) (p : Y)
    (R : G → ℝ → X) (M : G → ℝ → Y)
    (L : ℝ) (b : G → ℝ → ℝ) (H : ℝ) (z : Z) : Prop :=
  P.mul o p ≤ z ∧ ∀ j t, 0 < t → t ≤ H →
    P.mul (R j t) (pulse p (M j (L*t)) (L*t) (fun x => t * b j x)) ≤ z

/-- The transmission assertion. -/
def Shield (P : BT.Product X Y Z) (o : X) (p : Y)
    (R : G → ℝ → X) (M : G → ℝ → Y)
    (L A : ℝ) (i : G) (δ : G → ℝ) (probes : Set X) : Prop :=
  ∀ ⦃b⦄, Funds L A b → ∀ ε : ℝ, 0 < ε → ∃ H : ℝ, 0 < H ∧
    ∀ ⦃z⦄, Screens P o p R M L b H z →
      ∀ x ∈ probes,
        let t := L * (∑ j, δ j)
        P.mul x (pulse p (M i t) t (receipt b δ)) ≤ shift z ε

/-- Approximate recovery by joins. -/
def Catch (floor : X) (probes : Set X) (goal : X) (η : ℝ) : Prop :=
  ∀ S : Set X, floor ∈ S → probes ⊆ S → (∀ a ∈ S, ∀ b ∈ S, a ⊔ b ∈ S) →
    ∃ x ∈ S, gap goal x ≤ η

variable {b : G → ℝ → ℝ} {L A : ℝ} {δ : G → ℝ}

omit [Fintype G] in
lemma Funds.speed_one (hb : Funds L A b) (j : G) {t : ℝ} (ht : 0 ≤ t) :
    Speed (L*t) (fun x => t * b j x) := by
  intro x y
  rw [← mul_sub,mul_comm L,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb.speed j x y) ht

lemma Funds.receipt_speed (hb : Funds L A b) (hδ : 0 ≤ δ) :
    Speed (L * (∑ j, δ j)) (receipt b δ) := by
  intro x y
  unfold receipt
  rw [← Finset.sum_sub_distrib,Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum (fun j _ => hb.speed_one j (hδ j) x y)

lemma Funds.receipt_le (hb : Funds L A b) (hδ : 0 ≤ δ) (x) :
    receipt b δ x ≤ (∑ j, δ j) * A := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb.le j _) (hδ j)

lemma Funds.receipt_mono (hb : Funds L A b) : Monotone (receipt b) :=
  fun _ _ h _ => Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (h _) (hb.nonneg ..)

variable {P : BT.Product X Y Z} {o : X} {p : Y} {R : G → ℝ → X} {M : G → ℝ → Y}
    {i : G} {probes : Set X} {F η : ℝ} {goal : X}

lemma Shield.gap_bound [BT.Charted Y] (hs : Shield P o p R M L A i δ probes)
    (hc : Catch (shift o (-F)) probes goal η) (hb : Funds L A b)
    (hδ : 0 ≤ δ) (ht : 0 < L * ∑ j, δ j) (hF : (∑ j, δ j) * A ≤ F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℝ, 0 < H ∧ ∀ z, Screens P o p R M L b H z →
      let t := L * ∑ j, δ j
      gap (P.mul goal (pulse p (M i t) t (receipt b δ)) ⊔ P.mul o p) z ≤
        η * BT.mass Y + BT.mass Z * ε := by
  let t := L * ∑ j, δ j
  let y := pulse p (M i t) t (receipt b δ)
  have hy : y ≤ shift p F :=
    pulse_le_base _ _ ht (hb.receipt_speed hδ) F fun _ => (hb.receipt_le hδ _).trans hF
  obtain ⟨H,hH,h⟩ := hs hb ε hε
  refine ⟨H,hH, fun z hz => ?_⟩
  have hz' : z ≤ shift z ε := (shift_zero z).ge.trans (shift_mono le_rfl hε.le)
  obtain ⟨x,hx,he⟩ := hc {x | P.mul x y ≤ shift z ε} (by
    refine (P.mul_mono le_rfl hy).trans ?_
    rw [P.mul_shift,P.shift_mul,shift_shift,neg_add_cancel,shift_zero]
    exact hz.1.trans hz')
    (fun x hx => h hz x hx)
    (fun a ha b hb' => (P.sup_mul ..).trans_le (sup_le ha hb'))
  change P.mul x y ≤ shift z ε at hx
  dsimp only
  rw [gap_eq,sup_assoc,sup_eq_right.mpr hz.1, ← gap_eq]
  refine (gap_triangle _ _ _).trans (add_le_add ((gap_anti_right hx _).trans ?_) ?_)
  · rw [gap, ← P.inf_mul, P.rank_mul]
    exact mul_le_mul_of_nonneg_right he BT.mass_nonneg
  · rw [gap, inf_eq_right.mpr hz',rk_shift, add_sub_cancel_left]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
