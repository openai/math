module

public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.API
import Mathlib.Tactic.Linarith

/-!
# Verifying the slit hypothesis

Induction up to ±h in unit steps, and a criterion for displacement
via a grading and symmetry.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk

open Combinatorics.Langlands
open Node Heat

-- visited through first exit
@[expose] def Stage (h : ℕ) (w : Node) : Prop := Inside h w ∨ Fail h w ∨ Win h w

variable {h : ℕ} {w : Node}

lemma Fail.stage (hw : Fail h w) : Stage h w := .inr (.inl hw)
lemma Win.stage (hw : Win h w) : Stage h w := .inr (.inr hw)

lemma Stage.of_left (hw : Stage h w.left) : Inside h w := by
  have e : w.left.pos = -(w.nl+1) := by rw [left_pos]; unfold nl; omega
  have := w.nl_nonneg
  simp only [Stage, Inside, Fail, Win, left_nr, left_nl] at *
  omega

lemma Stage.of_right (hw : Stage h w.right) : Inside h w := by
  have e : w.right.pos = w.nr+1 := by rw [right_pos]; unfold nr; omega
  have := w.nr_nonneg
  simp only [Stage, Inside, Fail, Win, right_nr, right_nl] at *
  omega

@[expose] def level (h : ℕ) (w : Node) : ℕ := ((h:ℤ) + w.pos).toNat

lemma Fail.level_eq (hw : Fail h w) : level h w = 0 := by simp [level, hw.1]

lemma Win.level_eq (hw : Win h w) : level h w = 2*h := by
  rw [level, hw.1]; omega

section
variable {X : Type*} [PartialOrder X]

lemma Heat.stage_induction (H : Heat X) (P : ℕ → (X → X) → Prop)
    (base : P h id)
    (up : ∀ i, 0 < i → i < 2*h → ∀ f, P i f → P (i+1) (H.up ∘ f))
    (down : ∀ i, 0 < i → i < 2*h → ∀ f, P i f → P (i-1) (H.down ∘ f))
    (hw : Stage h w) :
    P (level h w) (H.run w) := by
  induction w with
  | root =>
    rw [show level h root = h by simp [level]]
    exact base
  | left w ih =>
    have inside := hw.of_left
    have prev := ih (.inl inside)
    unfold Inside nl nr at inside
    have lo : w.a + 1 ≤ level h w := by unfold level; omega
    have hi : level h w < 2*h := by unfold level; omega
    have p (k : ℕ) (hk : k ≤ w.a+1) :
        P (level h w - k) (H.down^[k] ∘ H.run w) := by
      induction k with
      | zero => exact prev
      | succ k ihk =>
        rw [← Nat.sub_sub, Function.iterate_succ', Function.comp_assoc]
        exact down _ (by omega) (by omega) _ (ihk (by omega))
    rw [show level h w.left = level h w - (w.a+1) by unfold level; rw [left_pos]; omega]
    exact p _ le_rfl
  | right w ih =>
    have inside := hw.of_right
    have prev := ih (.inl inside)
    unfold Inside nl nr at inside
    have lo : 0 < level h w := by unfold level; omega
    have hi : level h w + (w.b+1) ≤ 2*h := by unfold level; omega
    have p (k : ℕ) (hk : k ≤ w.b+1) :
        P (level h w + k) (H.up^[k] ∘ H.run w) := by
      induction k with
      | zero => exact prev
      | succ k ihk =>
        rw [← Nat.add_assoc, Function.iterate_succ', Function.comp_assoc]
        exact up _ (by omega) (by omega) _ (ihk (by omega))
    rw [show level h w.right = level h w + (w.b+1) by unfold level; rw [right_pos]; omega]
    exact p _ le_rfl

lemma Heat.stage_run (H : Heat X) (x : ℕ → X)
    (up : ∀ i, 0 < i → i < 2*h → H.up (x i) = x (i+1))
    (down : ∀ i, 0 < i → i < 2*h → H.down (x i) = x (i-1))
    (hw : Stage h w) :
    H.run w (x h) = x (level h w) :=
  H.stage_induction (fun i f => f (x h) = x i) rfl
    (fun i lo hi _ e => (congrArg H.up e).trans (up i lo hi))
    (fun i lo hi _ e => (congrArg H.down e).trans (down i lo hi))
    hw
end

variable {L M : Type*} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]

lemma State.tr_map_pres (F : State L) (ρ : RankFn L) (σ : RankFn M)
    (Γ : BoundedOrderHom L M) (h : ∀ x, σ (Γ x) = ρ x) :
    (F.map Γ).tr σ = F.tr ρ := by rw [tr_map, funext h]

lemma State.d1_map_pres_le (F G : State L) (ρ : RankFn L) (σ : RankFn M)
    (Γ : BoundedOrderHom L M) (h : ∀ x, σ (Γ x) = ρ x) :
    (F.map Γ).d1 (G.map Γ) σ ≤ F.d1 G ρ := by
  rw [← one_mul (F.d1 G ρ)]
  apply d1_map_le
  intro x
  rw [h, one_mul, ← h ⊥, map_bot Γ]

lemma displaced_of_grading {S : L ≃o L} {ρ : RankFn L} {F J : State L} {t : ℕ} {B : ℝ}
    (hp : ∀ x, ρ (S x) = ρ x)
    (σ : RankFn M)
    (Γ : BoundedOrderHom L M) (hg : ∀ x, σ (Γ x) = ρ x)
    (e : M ≃o M) (he : ∀ x, σ (e x) = σ x)
    (big : 2 * B * ρ ⊤ ≤ (J.map Γ).d1 (State.liftIso e (J.map Γ)) σ)
    (cover : ∀ w i, let x := (ord S).run w (F i)
      e (Γ x) ≤ Γ ((ord S).up^[t] x)) :
    Displaced S ρ F J t B := by
  intro w G
  let P := J.map Γ
  let Q := G.map Γ
  let R := ((ord S).states.up^[t] G).map Γ
  let E := State.liftIso e
  have q : Q ≤ R := State.map_mono Γ ((ord S).states.le_up_iter _ _)
  have eq : E Q ≤ R := by
    intro i
    simp only [E, State.liftIso_apply, Q, R, G, State.map_apply,
      states_up_iter_apply, states_run_apply]
    exact cover w i
  have eqtr : (E Q).tr σ = Q.tr σ :=
    Q.tr_map_pres σ σ (State.isoHom e) he
  have grow : R.tr σ - Q.tr σ ≤ t * G.tr (boundary S ρ) := by
    unfold R Q
    rw [State.tr_map_pres _ ρ σ Γ hg, State.tr_map_pres _ ρ σ Γ hg]
    exact (ord_active hp).states.up_iter t G
  have gate : Q.d1 (E Q) σ ≤ 2 * (t * G.tr (boundary S ρ)) := by
    apply le_trans (Q.d1_triangle R (E Q) σ)
    rw [State.d1_of_le σ q, R.d1_comm, State.d1_of_le σ eq, eqtr]
    linarith only [grow]
  have close : P.d1 Q σ ≤ J.d1 G ρ := J.d1_map_pres_le G ρ σ Γ hg
  have both : (E Q).d1 (E P) σ ≤ J.d1 G ρ := by
    rw [State.d1_comm]
    exact (P.d1_map_pres_le Q σ σ (State.isoHom e) he).trans close
  change _ ≤ P.d1 (E P) σ at big
  linarith only [big, gate, close, both, P.d1_triangle Q (E P) σ, Q.d1_triangle (E Q) (E P) σ]

end OAI.NumberTheory.Langlands.LatticeModifications.Walk
