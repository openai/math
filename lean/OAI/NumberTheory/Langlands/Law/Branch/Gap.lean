module

public import OAI.NumberTheory.Langlands.Law.Branch.Fork
public import OAI.NumberTheory.Langlands.TreeGroup
public import OAI.NumberTheory.Langlands.SignExtraction
import OAI.NumberTheory.Langlands.LawShear

/-! # Forcing large discrepancies -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Law.Branch

open InformationTheory.Langlands

open NFlag Finset Real

/-- Scale of the forced discrepancy. -/
def gain (k : ℕ) : ℝ := √(k / log k)

theorem gain_large (D : ℝ) (hD : 0 ≤ D) :
    ∃ k₀, ∀ k, k₀ ≤ k → D ≤ gain k := by
  obtain ⟨k₀,h⟩ := exists_nat_gt (max 1 ((2*D^2)^2))
  refine ⟨k₀, ?_⟩
  intro k hk
  have a := h.trans_le (show (k₀:ℝ) ≤ k by exact_mod_cast hk)
  obtain ⟨one,t⟩ := max_lt_iff.mp a
  have p : (0:ℝ) < k := zero_lt_one.trans one
  have s : (2 * D^2) ≤ √k := Real.le_sqrt (by positivity) p.le |>.mpr t.le
  have l := log_le_sub_one_of_pos (sqrt_pos_of_pos p)
  rw [Real.log_sqrt p.le] at l
  apply (Real.le_sqrt hD (div_nonneg p.le (log_pos one).le)).mpr
  apply (le_div_iff₀ (log_pos one)).mpr
  have v : log k ≤ 2*√k := by linarith only [l]
  linarith only [Real.sq_sqrt p.le, mul_le_mul_of_nonneg_right s (sqrt_nonneg k),
    mul_le_mul_of_nonneg_left v (sq_nonneg D)]

abbrev Back (k r : ℕ) := Slots (Fin (2^r)) k

@[simp] theorem card_back (k r) :
    Fintype.card (Back k r) = 2 ^ (k * 2^r) := by
  simp [Back, Slots, pow_mul]

section
variable {A : Ac} [Abel A] [QLinear A] {P : A}
  {n m : ℕ} {S : Type*} [Finite S]

private def wingMatrix (u : Fin n → MatIso S S) :
    Matrix (Leaves n × S) (Leaves n × S) ℚ :=
  Matrix.of fun a b => wing (fun j => (u j).mat) a.1 b.1 a.2 b.2

private theorem wing_loss {F : NFlag m (Sb (copies (Leaves n × S) P))}
    {u : Fin n → MatIso S S} {d}
    (h : F.MatLoss (wingMatrix u) d) :
    Loss (wingMap (fun j => ((u j).iso P).hom))
      (F.group (Equiv.refl _)) (F.group (Equiv.refl _)) d := by
  apply Loss.group h
  intro a b i j
  rw [wingMap, bipro.entry_matrix, wing, bipro.entry_sum, bipro.entry_scalar]
  simp only [Equiv.refl_symm, Equiv.refl_apply, wingMatrix, Matrix.of_apply,
    wing, Matrix.sum_apply]
  rw [sum_smul]
  refine sum_congr rfl fun l _ => ?_
  split
  · exact (bipro.entry_scalar P _ _ _).symm
  · simp


end

open scoped BigOperators

set_option backward.isDefEq.respectTransparency.types false in
/-- Request a large discrepancy contingent on lower switching bounds
on head flags in the back register. -/
theorem force_fork [SignAPI.{0}] (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀, ∀ k : ℕ, k₀ ≤ k → ∀ r : ℕ,
    let n := 2^k
    let S := Back k r
    let K := Leaves n × S
    ∃ b : KraftBook (Matrix K K ℚ),
      ∀ (A : Ac.{0}) [Abel A] [Measured A] [QLinear A]
        {P : A}, 0 < len A P → ∀ {m : ℕ} (F : NFlag m (Sb (copies K P))),
        b.All (fun M t => F.MatLoss M (B * (t + 1))) →
        let V := copies S P
        let G := F.group (Equiv.refl _)
        (∀ y, k * (2:ℝ)^r ≤ B * (G.head (order n) y).switchRms ^ 2) →
          ∃ j : Fin n,
            gain k * len A (copies (Leaves n) V) ≤ C * discrepancy G j := by
  obtain ⟨C,cp,k₀,s⟩ := SignAPI.bound.{0} (B*3)
  obtain ⟨k₁,hg⟩ := gain_large (2 * C * (4 * (280 * (B * 3)) + 4 * (B * 3))) (by positivity)
  refine ⟨16 * C, by positivity, max (max k₀ k₁) 2, ?_⟩
  intro k hk r n S K
  obtain ⟨hk',two⟩ := max_le_iff.mp hk
  obtain ⟨lo,hi⟩ := max_le_iff.mp hk'
  obtain ⟨d,-⟩ : ∃ d : Blocks (Fin n) k, _ := Blocks.exists_equiv (Equiv.refl _)
  let i : Fin (2^r) := ⟨0, by positivity⟩
  let v (x : S) := x i
  obtain ⟨b,sign⟩ := s k lo _ r (Fintype.card_fin _) i
  let c : K ≃ S × Leaves n := Equiv.prodComm ..
  let e : Fin n ≃ Leaves k := Fintype.equivOfCardEq (by simp [n])
  let u (j) := MatIso.character v (e j)
  refine ⟨.pair
    (.pair (d.bitBook.map (blockMat (Equiv.refl K) (Equiv.refl K)))
      (b.map (blockMat c c)))
    (.pair (.one (wingMatrix (fun _ => MatIso.refl S))) (.one (wingMatrix u))), ?_⟩
  intro A _ _ _ P hp m F h V G sw
  have vp : 0 < len A V := by
    unfold V
    rw [len_copies]
    rw [card_back]
    positivity
  have up : G.switchRms ≤ √n * (280 * (B * 3)) := by
    have bnd := d.switch_bit_le G (D := B*3) fun z =>
      Loss.mono (MatLoss.group (Equiv.refl K) (h.left.left.map z))
        (by rw [mul_assoc]; gcongr; omega)
    simpa only [n, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using bnd
  have motion (y) :
      gain k * len A V ≤ C * (G.head (order n) y).avgSign v := by
    apply sign
    · intro z
      have hklog : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) (by simpa)
      have step := MatLoss.group_right (Equiv.refl K) (h.left.right.map z)
      exact (step.head_map (order n) y).mono (by rw [mul_assoc]; gcongr; omega)
    · exact (sw y).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : B ≤ B*3)) (sq_nonneg _))
  have l₀ : Loss (wingMap (fun _ => aid V)) G G (B*3) := by
    simpa using wing_loss h.right.left.one
  let op (j) := (u j).iso P
  have hiFork := fork_le G vp op l₀ (wing_loss h.right.right.one)


  let L := len A (copies (Leaves n) V)
  have mov (y) : n * (gain k * len A V) ≤
      C * ∑ j, (G.head (order n) y).d1 ((G.head (order n) y).along (op j)) := by
    refine (mul_le_mul_of_nonneg_left (motion y) (Nat.cast_nonneg n)).trans_eq ?_
    rw [mul_left_comm, ← card_mul_expect, avgSign, card_univ, Fintype.card_fin]
    exact congrArg (fun x => C * ((n:ℝ) * x)) (Fintype.expect_equiv e _ _ (fun _ => rfl)).symm
  have mv := sum_le_sum (s := univ) (fun y _ => mov y)
  rw [sum_const, ← mul_sum, card_univ, nsmul_eq_mul] at mv
  let D : ℝ := 4 * (280 * (B * 3)) + 4 * (B * 3)
  have lp : 0 ≤ L := (len A).nonneg _
  have agg : n * (gain k * L) ≤ C * (n * D * L + 8 * ∑ j, discrepancy G j) := by
    rw [show n * (gain k * L) = (Fintype.card (Leaves n) : ℝ) * (n * (gain k * len A V))
      by unfold L; rw [len_copies]; ring]
    refine mv.trans (mul_le_mul_of_nonneg_left (hiFork.trans ?_) cp.le)
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ lp) le_rfl
    rw [Nat.cast_mul, Nat.cast_ofNat]
    refine (add_le_add (mul_le_mul_of_nonneg_left up (by positivity)) le_rfl).trans_eq ?_
    unfold D
    rw [← mul_assoc _ _ (280 * _), mul_assoc 4, mul_self_sqrt (by positivity)]
    ring
  have : Nonempty (Fin n) := ⟨⟨0,by unfold n; positivity⟩⟩
  change ∃ j, gain k * L ≤ _
  by_contra! hn
  have neg := sum_lt_sum_of_nonempty univ_nonempty (fun j _ => hn j)
  rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at neg
  have g : 2 * C * D ≤ gain k := hg k hi
  linarith only [neg, agg, mul_le_mul_of_nonneg_right g (mul_nonneg (Nat.cast_nonneg n) lp)]

end OAI.NumberTheory.Langlands.Law.Branch

