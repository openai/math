module

public import OAI.NumberTheory.Langlands.Law.Branch.Layout
public import OAI.NumberTheory.Langlands.Law.Branch.Gap
public import OAI.NumberTheory.Langlands.SeedMarked

import OAI.NumberTheory.Langlands.Law.Branch.Request
import OAI.NumberTheory.Langlands.SignChain

/-!
# Selector flags

One seed flag to produce flags (depending on placement/labels). Works both
for the binary tree estimate and the (homogeneous or heterogeneous)
exchange argument.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Law.Branch

open Script NFlag

abbrev Row (k : ℕ) := Leaves (2^k)
abbrev Lane (k : ℕ) := Fin (2^(k+k))
abbrev Line (α : Type) (k r : ℕ) :=
  Tape α (Row k × Lane k) (Row k × Back k r)

variable {α : Type} [Fintype α]

/-- Guarantees for all evaluations of a flag on an array of "chips"
(e.g. operator tuples varying by row). -/
def Program
    {A : Ac.{0}} [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
    (D : ℕ) (C : ℝ) (ε : α) (μ : α → α → Option α)
    {k r m : ℕ} (i : Lane k) {P : A}
    (F : NFlag m (Sb (copies (Line α k r) P))) : Prop :=
  ∀ (x : Row k → Chip A ε), (∀ y, 0 < len A (x y).obj) →
    (∀ y, (x y).HasTable μ) →
  ∀ {X : A} (L : Layout (Lane k) x P X), 0 < len A X →
    let p := fun y => L.leafSlots (Back k r) y i
    let G := L.out F
    -- Controlled operator loss.
    (∀ u, Loss (bipro.map (fun y => (p y).insert ((x y).op u))) G G D) ∧
    -- Balance of each head at the distinguished lane of the same row.
    (∀ o y, (G.head o y).Balanced (p y) (18 * D)) ∧
    -- Large discrepancy.
    ∃ j, gain k * len A (copies (Row k) (copies (Back k r) X)) ≤ C * discrepancy G j

private theorem size (d₀ k B T : ℕ) (kp : 0 < k) :
    ∃ r : ℕ, d₀ ≤ k * 2^r ∧
      ∀ x y : ℝ, 0 ≤ x → (k * 2^r ≤ B * x^2) → x ≤ y + 6 * T →
        k * 2^r ≤ (B * 2 * 2 : ℕ) * y^2 := by
  let s := 4 * B * (6*T)^2
  let r := max d₀ s
  have hr : max d₀ s ≤ k * 2^r :=
    Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ kp)
  refine ⟨r, le_of_max_le_left hr, ?_⟩
  intro x y hx h xy
  have hr' : 4 * B * (6*(T:ℝ))^2 ≤ k * 2^r := by exact_mod_cast le_of_max_le_right hr
  have hxy : x^2 ≤ 2 * y^2 + 2 * (6 * T : ℝ)^2 := by
    linarith only [sq_nonneg (y - 6*T), sq_le_sq' (by linarith only [xy,hx]) xy]
  push_cast
  linarith only [hr',h,mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg B)]

attribute [local instance] signAPI

theorem programs (B : ℕ) (ε : α) (μ : α → α → Option α) {a}
    (ca : Fintype.card α = 2 ^ a) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧ ∃ k₀, ∀ k, k₀ ≤ k →
    ∀ {A : Ac.{0}} [Abel A] [Measured A] [Tensor A] [TensorMeasured A] [QLinear A]
      {mark : FlagMark A}, SeedMarked B mark →
    ∃ (i : Lane k) (r : ℕ) (P : A), 0 < len A P ∧
      ∃ (m : ℕ) (F : NFlag m (Sb (copies (Line α k r) P))),
        mark F ∧ Program D C ε μ i F := by
  obtain ⟨C,cp,k₀,ff⟩ := force_fork (B * 2 * 2)
  refine ⟨B * 2 * (a+5), C, cp, max k₀ 1, ?_⟩
  intro k hk A _ _ _ _ _ _ seed
  obtain ⟨d₀,s⟩ := seed
  let n := 2 ^ k
  have cy : Fintype.card (Row k) = 2^n := card_leaves
  have ci : Fintype.card (Lane k) = n^2 := by simp [Lane, n, pow_add, sq]
  let w := a * Fintype.card (Row k × Lane k)
  have cw : Fintype.card (Row k × Lane k → α) = 2^w := by
    rw [Fintype.card_fun, ca, ← pow_mul]
  obtain ⟨r,rd,bd⟩ := size d₀ k B (B * 2 * (2*(w+n)+3)) (le_of_max_le_right hk)
  obtain ⟨b,-⟩ : ∃ b : Blocks (Lane k) (k+k), _ := Blocks.exists_equiv (Equiv.refl _)
  obtain ⟨l,bal⟩ := balance_book (V := Back k r)
    (by unfold n; exact Nat.one_le_pow _ _ (by decide))
    (B * 2) ca ci cy.le b ε μ
  obtain ⟨f,gap⟩ := ff k (le_of_max_le_left hk) r
  obtain ⟨q,sw⟩ := switch_book (B * 2) cw.le cy.le ε f
  have cd : Fintype.card (Line α k r) = 2 ^ (w + (n + k * 2^r)) := by
    rw [Fintype.card_prod, cw, Fintype.card_prod, cy, card_back, pow_add, pow_add]
  have le : k * 2^r ≤ w + (n + k * 2^r) := Nat.le_add_left _ _ |>.trans (Nat.le_add_left _ _)
  obtain ⟨P,pos,m,F,hm,h,t⟩ := s _ (rd.trans le) _ cd (l.pair q)
  refine ⟨b.start,r,P,pos,m,F,hm,?_⟩
  intro x hx mul X L xp p G
  have up (z : ℕ) : B * (1+z+1) ≤ B * 2 * (z+1) := by rw [mul_assoc]; gcongr; omega
  obtain ⟨loss,balance⟩ := bal A F (fun j => Loss.mono (h.left j) (up _)) x hx mul L xp
  refine ⟨loss,balance,?_⟩
  obtain ⟨E,e,lossE,rms⟩ := sw A F (fun j => Loss.mono (h.right j) (up _)) x L xp
  unfold G
  rw [← e]
  apply gap A xp E lossE
  intro y
  rw [e]
  apply bd F.switchRms _ F.switchRms_nonneg _ (rms _ y)
  exact le_trans (by exact_mod_cast le) t

end OAI.NumberTheory.Langlands.Law.Branch
