module

public import OAI.NumberTheory.Langlands.Noise.Channel.Roll
public import OAI.NumberTheory.Langlands.Noise.Pad
import OAI.NumberTheory.Langlands.EN.ReadLine
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Binary midpoint trees of iid samples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise.Channel

open EN Lab

variable {n : ℕ}

/-- Tree midpoint, with `2^n` leaves. -/
def tree {X : Type} [Dist X] : {n : ℕ} → (Slot n → X) → X
  | 0, x => x ()
  | _+1, x =>
    interp (tree (fun i => x (Sum.inl i))) (tree (fun i => x (Sum.inr i))) (1/2)

section

variable {X : Type} [MetricSpace X] [CAT0 X]

omit [CAT0 X] in
lemma tree_mem {S : Set X} (h : GeoConvex S)
    (x : Slot n → X) (hx : ∀ i, x i ∈ S) : tree x ∈ S := by
  induction n with
  | zero => exact hx ()
  | succ n ih =>
    rw [tree]
    exact h (ih _ (fun _ => hx _)) (ih _ (fun _ => hx _)) (by norm_num) (by norm_num)

lemma tree_const (x : X) : tree (fun _ : Slot n => x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tree, ih, ← dist_eq_zero, dist_interp_left _ _ (by norm_num) (by norm_num), dist_self,
      mul_zero]

lemma tree_dist (x y : Slot n → X) (r : ℝ) (h : ∀ i, dist (x i) (y i) ≤ r) :
    dist (tree x) (tree y) ≤ r := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    rw [tree, tree]
    apply (dist_interp_interp_le _ _ _ _ (by norm_num) (by norm_num)).trans
    have l := ih (fun i => x (Sum.inl i)) (fun i => y (Sum.inl i)) (fun _ => h _)
    have r := ih (fun i => x (Sum.inr i)) (fun i => y (Sum.inr i)) (fun _ => h _)
    linarith only [l, r]

end

variable {G : Geo finiteKit} {A B : Lab finiteKit}

lemma tree_push (x : Slot n → State G A) (e : Gate A B) :
    tree (fun i => push e (x i)) = push e (tree x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tree, tree, push_interp, ← ih, ← ih]

lemma tree_tens (x : Slot n → State G A) (y : Slot n → State G B) :
    tree (fun i => x i ⊗ₑ y i) = tree x ⊗ₑ tree y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tree, tree, tree, ← interp_tens, ← ih, ← ih]

variable (G)
variable {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β] (C : Channel α β)

/-- The tree state on the input plus auxiliary. -/
def center (R : Roll C n A) : State G ((ofFinite α).prod A) :=
  tree (fun i => tag G (R.piece C i))

lemma center_succ (R : Roll C (n+1) A) :
    center G C R = interp (center G C R.left) (center G C R.right) (1/2) := by
  rw [center, tree, center, center]
  rfl

lemma center_dist_zero_same (R S : Roll C n A) :
    dist (center G C R) 0 = dist (center G C S) 0 := by
  obtain ⟨e,he⟩ := R.match_roll S
  have h : push e (center G C R) = center G C S := by
    rw [center, center, ← tree_push]
    apply congrArg tree
    funext i
    apply push_tag
    intro x y
    simp only [Roll.piece_apply, he]
  rw [← h, dist_push_zero]

lemma tag_extend {D E F : Lab finiteKit} (p : Piece D F) (q : Piece A F)
    (e : Gate A (D.prod E)) (h : ∀ a, q a = p (e a).1) :
    push e (tag G q) = tag G p ⊗ₑ 0 := by
  rw [push_tag G e q (p.comp (.fst _ _)) (by simp [h]), tag_comp]
  exact push_refl _

private lemma center_extend {D E : Lab finiteKit} (R : Roll C n D) (S : Roll C n A)
    (e : Gate ((ofFinite α).prod A) (((ofFinite α).prod D).prod E))
    (h : ∀ i z, S.piece C i z = R.piece C i (e z).1) :
    push e (center G C S) = center G C R ⊗ₑ 0 := by
  rw [center, center, ← tree_push]
  refine (congrArg tree (funext (fun i => tag_extend G _ _ e (h i)))).trans ?_
  rw [tree_tens, tree_const]

lemma center_padL (R : Roll C n A) (B : Lab finiteKit) :
    push (Gate.assoc _ _ _).symm (center G C (R.padL B)) = center G C R ⊗ₑ 0 :=
  center_extend G C _ _ _ (fun _ _ => rfl)

lemma center_padR (S : Roll C n B) (A : Lab finiteKit) :
    push (padSwap _ _ _) (push (Gate.assoc _ _ _).symm (center G C (S.padR A))) =
      center G C S ⊗ₑ 0 := by
  rw [← push_trans]
  exact center_extend G C _ _ _ (fun _ _ => rfl)

lemma center_dist_zero (R : Roll C n A) (S : Roll C n B) :
    dist (center G C R) 0 = dist (center G C S) 0 := by
  have h₁ : dist (center G C (R.padL B)) 0 = dist (center G C R) 0 := by
    rw [← dist_push_zero (Gate.assoc _ _ _).symm, center_padL]
    simpa using dist_tens_tens_right (center G C R) 0 (0 : State G B)
  have h₂ : dist (center G C (S.padR A)) 0 = dist (center G C S) 0 := by
    rw [← dist_push_zero (Gate.assoc _ _ _).symm, ← dist_push_zero (padSwap _ _ _),
      center_padR]
    simpa using dist_tens_tens_right (center G C S) 0 (0 : State G A)
  rw [← h₁, ← h₂]
  exact center_dist_zero_same ..

lemma center_padDist (R : Roll C n A) (S : Roll C n B) :
    padDist (center G C R) (center G C S) =
      dist (center G C (R.padL B)) (center G C (S.padR A)) := by
  conv_rhs =>
    rw [← dist_push (Gate.assoc _ _ _).symm, ← dist_push (padSwap _ _ _),
      center_padL, center_padR]
  rfl

lemma center_join (R : Roll C n A) (S : Roll C n B) :
    center G C (R.join S) =
      interp (center G C (R.padL B)) (center G C (S.padR A)) (1/2) :=
  center_succ ..

/-- Two independent trees form a deeper tree. CAT(0) gives a drop in
squared norm by at least a quarter the squared distance. -/
lemma tree_drop {u : ℕ → ℝ}
    (hu : ∀ n A (R : Roll C n A), dist (center G C R) 0 ^ 2 = u n)
    (R : Roll C n A) (S : Roll C n B) :
    padDist (center G C R) (center G C S) ^ 2 ≤ 4 * (u n - u (n+1)) := by
  rw [center_padDist]
  have h := dist_interp_sq_le (center G C (R.padL B)) (center G C (S.padR A)) 0
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [← center_join, hu, hu, hu] at h
  linarith only [h]

lemma tree_drop_le {u : ℕ → ℝ}
    (hu : ∀ n A (R : Roll C n A), dist (center G C R) 0 ^ 2 = u n)
    {m} (h : n ≤ m) (R : Roll C n A) (S : Roll C m B) :
    padDist (center G C R) (center G C S) ≤ √(4 * (u n - u (n+1))) := by
  induction m, h using Nat.le_induction with
  | base => exact Real.le_sqrt_of_sq_le (tree_drop G C hu R S)
  | succ m h ih =>
    unfold padDist
    rw [center_succ]
    rw [dist_comm, ← interp_self (0 : State G A) (1/2), ← interp_tens]
    apply (dist_interp_le _ _ _ (by norm_num) (by norm_num)).trans
    have l := ih S.left
    have r := ih S.right
    unfold padDist at l r
    rw [dist_comm] at l r
    linarith only [l,r]

open _root_.Filter Topology

lemma padded_cauchy {A B : ℕ → Lab finiteKit}
    (R : ∀ n, Roll C n (A n)) (S : ∀ n, Roll C n (B n)) :
    Tendsto (fun p : ℕ × ℕ => padDist (center G C (R p.1)) (center G C (S p.2))) atTop (𝓝 0) := by
  let u n := dist (center G C (R n)) 0 ^ 2
  have hu : ∀ n L (T : Roll C n L), dist (center G C T) 0 ^ 2 = u n :=
    fun n _ T => congrArg (· ^ 2) (center_dist_zero G C T (R n))
  have ha : Antitone u := antitone_nat_of_succ_le (fun n => by
    have h := (sq_nonneg _).trans (tree_drop G C hu (R n) (R n))
    linarith only [h])
  have hb : BddBelow (Set.range u) := ⟨0, Set.forall_mem_range.mpr (fun _ => sq_nonneg _)⟩
  have t := tendsto_atTop_ciInf ha hb
  let d n := √(4 * (u n - u (n+1)))
  have td : Tendsto d atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero, Real.sqrt_zero] using!
      ((t.sub (t.comp (tendsto_add_atTop_nat 1))).const_mul 4).sqrt
  have td' : Tendsto (fun p : ℕ × ℕ => max (d p.1) (d p.2)) atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    simpa using (td.comp tendsto_fst).max (td.comp tendsto_snd)
  refine squeeze_zero (fun _ => padDist_nonneg ..) (fun ⟨n,m⟩ => ?_) td'
  rcases le_total n m with h|h
  · exact le_max_of_le_left (tree_drop_le G C hu h ..)
  rw [padDist_comm]
  exact le_max_of_le_right (tree_drop_le G C hu h ..)

/-- Limit definition of the channel state (used on the rational domain). -/
def rational : State G (ofFinite α) :=
  Classical.epsilon fun x => ∀ (A : ℕ → Lab finiteKit) (R : ∀ n, Roll C n (A n)),
    Tendsto (fun n => dist (center G C (R n)) (x ⊗ₑ 0)) atTop (𝓝 0)

variable {G}

lemma limit (hG : Physical G) {A : ℕ → Lab finiteKit} (R : ∀ n, Roll C n (A n)) :
    Tendsto (fun n => dist (center G C (R n)) (rational G C ⊗ₑ 0)) atTop (𝓝 0) := by
  obtain ⟨x,hx⟩ := hG.padComplete (ofFinite α) A (fun n => center G C (R n)) (padded_cauchy G C R R)
  have h (B : ℕ → Lab finiteKit) (S : ∀ n, Roll C n (B n)) :
      Tendsto (fun n => dist (center G C (S n)) (x ⊗ₑ 0)) atTop (𝓝 0) := by
    have t := ((padded_cauchy G C R S).comp tendsto_atTop_diagonal).add hx
    rw [add_zero] at t
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => dist_pad_le (center G C (R n)) _ x) t
  have ex : ∃ x : State G (ofFinite α),
      ∀ (B : ℕ → Lab finiteKit) (S : ∀ n, Roll C n (B n)),
        Tendsto (fun n => dist (center G C (S n)) (x ⊗ₑ 0)) atTop (𝓝 0) := ⟨x,h⟩
  exact Classical.epsilon_spec ex A R

lemma dist_le_limit (hG : Physical G) {A : ℕ → Lab finiteKit} (R : ∀ n, Roll C n (A n))
    (x : State G (ofFinite α)) (b : ℕ → ℝ) (r : ℝ) (hb : Tendsto b atTop (𝓝 r))
    (h : ∀ n, dist (center G C (R n)) (x ⊗ₑ 0) ≤ b n) :
    dist (rational G C) x ≤ r := by
  rw [← zero_add r]
  refine ge_of_tendsto' ((limit C hG R).add hb) (fun n => ?_)
  rw [← dist_tens_tens_right (rational G C) x (0 : State G (A n))]
  apply (dist_triangle _ (center G C (R n)) _).trans
  rw [dist_comm _ (center G C (R n))]
  exact add_le_add le_rfl (h n)

lemma eq_limit (hG : Physical G) {A : ℕ → Lab finiteKit} (R : ∀ n, Roll C n (A n))
    (x : State G (ofFinite α)) (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ n, dist (center G C (R n)) (x ⊗ₑ 0) ≤ b n) :
    rational G C = x :=
  dist_le_zero.mp (dist_le_limit C hG R x b 0 hb h)

end OAI.NumberTheory.Langlands.Noise.Channel
