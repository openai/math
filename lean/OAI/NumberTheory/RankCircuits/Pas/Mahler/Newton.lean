module
public import OAI.NumberTheory.RankCircuits.Pas.Mahler.Bounds
public import OAI.NumberTheory.RankCircuits.Pas.Mahler.Twin

/-! Newton basis adapted to two chunks in either order. -/

public section
namespace OAI.NumberTheory.RankCircuits.Pas
open Matrix

variable {m : ℕ}

lemma reverse_scaled_inverse {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {d : ℤ} (hd : d ≠ 0)
    {A : Matrix ι κ ℤ} {B : Matrix κ ι ℤ} (h : A * B = d • 1) :
    B * A = d • 1 := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hb : (d : ℚ)⁻¹ • icast ℚ B * icast ℚ A = 1 := by
    apply (Matrix.mul_eq_one_comm_of_equiv e).mp
    rw [Matrix.mul_smul, ← icast_mul, h, icast_zsmul, icast_one,
      ← Int.cast_smul_eq_zsmul ℚ, inv_smul_smul₀ hdq]
  rw [Matrix.smul_mul, ← icast_mul, inv_smul_eq_iff₀ hdq, Int.cast_smul_eq_zsmul] at hb
  rw [← icast_one, ← icast_zsmul] at hb
  ext i j
  exact (Int.cast_injective (α := ℚ)) (congrFun (congrFun hb i) j)

@[expose] def twinJoin {α : Type*} (a b : Fin m → α) (i : Fin (2*m)) : α :=
  let p := (twinEquiv m).symm i
  (if p.1 then b else a) p.2

lemma twinJoin_first {α : Type*} (a b : Fin m → α) (i : Fin m) :
    twinJoin a b (fstRow i) = a i := by simp [twinJoin, fstRow]

lemma twinJoin_second {α : Type*} (a b : Fin m → α) (i : Fin m) :
    twinJoin a b (sndRow i) = b i := by simp [twinJoin, sndRow]

private lemma pas_surj (u : Fin m → ℤ) :
    ∃ v : Fin m → ℤ, ∀ i, ∑ j, pasM m i j * v j = u i := by
  refine ⟨diffM m *ᵥ u, fun i => ?_⟩
  show (pasM m *ᵥ diffM m *ᵥ u) i = _
  rw [mulVec_mulVec, pasM_mul_diffM, one_mulVec]

private lemma block_inv {ι : Type*} [DecidableEq ι]
    (e : Fin (2*m) ≃ ι) (N : Matrix ι (Fin (2*m)) ℤ)
    {d : ℤ} (g : Fin m → ℤ) (hg : ∀ i, g i ∣ d)
    (h11 : ∀ i j, N (e (fstRow i)) (fstRow j) = pasM m i j)
    (h12 : ∀ i j, N (e (fstRow i)) (sndRow j) = 0)
    (h22 : ∀ i j, N (e (sndRow i)) (sndRow j) = g i * pasM m i j) :
    ∃ B : Matrix (Fin (2*m)) ι ℤ, N * B = d • 1 := by
  choose c hc using hg
  have H (u : ι → ℤ) : ∃ v : Fin (2*m) → ℤ, ∀ i, ∑ j, N i j * v j = u i * d := by
    obtain ⟨a, ha⟩ := pas_surj (fun i => u (e (fstRow i)))
    let loss (i) := ∑ j, N (e (sndRow i)) (fstRow j) * a j
    obtain ⟨b, hb⟩ := pas_surj (fun i => c i * (u (e (sndRow i)) - loss i))
    refine ⟨twinJoin (fun j => a j * d) b, fun i => ?_⟩
    obtain ⟨k, rfl⟩ := e.surjective i
    rw [sum_twin]
    simp only [twinJoin_first, twinJoin_second, ← mul_assoc, ← Finset.sum_mul]
    induction k using twinCases with
    | h₁ i => simp [h11, h12, ha]
    | h₂ i =>
      simp_rw [h22, mul_assoc (g i), ← Finset.mul_sum, hb, ← mul_assoc, ← hc]
      show loss i * d + d * (u (e (sndRow i)) - loss i) = _
      ring
  choose b hb using fun j : ι => H (fun i => (1 : Matrix ι ι ℤ) i j)
  refine ⟨of (fun i j => b j i), ?_⟩
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, mul_comm d]
  exact hb j i

/-- A Bruhat-style triangularization over ℤ with controlled inverse. -/
structure NewtonData {ι κ : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder κ]
    [Fintype κ] (E : Matrix ι κ ℤ) (e : κ ≃ ι) (d : ℤ) where
  U : Matrix κ κ ℤ
  N : Matrix ι κ ℤ
  B : Matrix κ ι ℤ
  upper : ∀ i j, j < i → U i j = 0
  lower : ∀ i j, i < j → N (e i) j = 0
  factor : E * U = N
  right : N * B = d • 1
  left : B * N = d • 1

private lemma block_data {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℤ) (e : Fin (2*m) ≃ ι) {d : ℤ} (hd : d ≠ 0)
    (g : Fin m → ℤ) (hg : ∀ i, g i ∣ d)
    (f : Fin (2*m) → ℤ → ℤ) (hf : ∀ j, IsMahler (j.val + 1) (f j))
    (h11 : ∀ i j, f (fstRow j) (z (e (fstRow i))) = pasM m i j)
    (h12 : ∀ i j, f (sndRow j) (z (e (fstRow i))) = 0)
    (h22 : ∀ i j, f (sndRow j) (z (e (sndRow i))) = g i * pasM m i j) :
    Nonempty (NewtonData (binM (2*m) z) e d) := by
  let U : Matrix (Fin (2*m)) (Fin (2*m)) ℤ := of (fun i j => mcoeff (f j) i)
  let N := of (fun i j => f j (z i))
  obtain ⟨B, hB⟩ := block_inv e N g hg h11 h12 h22
  refine ⟨⟨U, N, B, fun i j h => (hf j).coeff_eq_zero h, ?_, ?_, hB,
    reverse_scaled_inverse e.symm hd hB⟩⟩
  · intro i j hij
    change f j (z (e i)) = 0
    induction i using twinCases <;> induction j using twinCases <;>
      simp only [Fin.lt_def, val_fstRow, val_sndRow] at hij
    · rw [h11, pasM_apply, Nat.choose_eq_zero_of_lt hij, Nat.cast_zero]
    · rw [h12]
    · omega
    · rw [h22, pasM_apply, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  · ext i j
    simpa only [N, U, Matrix.mul_apply, binM_apply, of_apply, smul_eq_mul] using
      (((hf j).mono j.isLt).newton (z i)).symm

private def pos (m : ℕ) (t : ℤ) (r : Bool) (x : ℤ) : ℤ :=
  if r then m - 1 + t - x else x - t

private lemma pos_index (t : ℤ) (r : Bool) (i : Fin m) :
    pos m t r ((orient r i : ℤ) + t) = i := by
  cases r
  · simp [pos, orient]
  · change (m : ℤ) - 1 + t - (i.rev + t) = _
    have := Fin.val_rev i
    omega

private lemma pos_mahler (m j : ℕ) (t : ℤ) (r : Bool) :
    IsMahler (j+1) (fun x => Ring.choose (pos m t r x) j) := by
  cases r
  · exact (isMahler_choose j).shift (-t)
  · refine ((isMahler_choose j).affine (-1) (m-1+t)).congr (fun x => ?_)
    congr 1
    simp [pos]; omega

private lemma g_dvd {t u : ℤ} {k : ℕ} (h : m ≤ (t-u).natAbs)
    (hk : (t-u).natAbs + 2*m ≤ k) (r : Bool) (i : Fin m) :
    Ring.choose (pos m t r (i+u)) m ∣ denom k := by
  cases r <;> simp only [pos, Bool.false_eq_true, ↓reduceIte] <;>
    apply choose_dvd_denom <;> omega

/--
Two disjoint chunks admit triangularization in any order and orientation of chunks.
The denominator is uniform (`lcm` up to `k`).
-/
theorem twin_newton (t : Bool → ℤ) (h : m ≤ (t true - t false).natAbs)
    {k : ℕ} (hk : (t true - t false).natAbs + 2*m ≤ k)
    (b : Bool) (rev : Bool → Bool) :
    Nonempty (NewtonData (binM (2*m) (twinNode t)) (twinOrder b rev) (denom k)) := by
  let p (b) := pos m (t b) (rev b)
  let G (x) := Ring.choose (p b x) m
  let g (i : Fin m) := G (orient (rev (!b)) i + t (!b))
  let f : Fin (2*m) → ℤ → ℤ := twinJoin (fun j x => Ring.choose (p b x) j)
    (fun j x => G x * Ring.choose (p (!b) x) j)
  have he : (t b - t (!b)).natAbs = (t true - t false).natAbs := by
    cases b <;> simp
    omega
  refine block_data _ _ (denom_pos k).ne' g (fun i =>
    g_dvd (t := t b) (u := t (!b)) (he.symm ▸ h) (by rw [he]; exact hk) _ _) f ?_ ?_ ?_ ?_
  · intro j
    induction j using twinCases with
    | h₁ j => rw [val_fstRow]; unfold f; rw [twinJoin_first]; exact pos_mahler ..
    | h₂ j =>
      rw [val_sndRow]
      unfold f; rw [twinJoin_second]
      exact ((pos_mahler m m (t b) (rev b)).mul
        (pos_mahler m j (t (!b)) (rev (!b)))).mono (by omega)
  · simp only [f, twinJoin_first, twinOrder_first, twinNode, p, pos_index, pasM_apply,
      Ring.choose_natCast, implies_true]
  · intro i j
    simp only [f, twinJoin_second, twinOrder_first, twinNode, G, p, pos_index,
      Ring.choose_natCast, Nat.choose_eq_zero_of_lt i.isLt, Nat.cast_zero, zero_mul]
  · simp only [f, twinJoin_second, twinOrder_second, twinNode, p, pos_index, g, pasM_apply,
      Ring.choose_natCast, implies_true]

theorem twin_inverse (t : Bool → ℤ) (h : m ≤ (t true - t false).natAbs)
    {k : ℕ} (hk : (t true - t false).natAbs + 2*m ≤ k) :
    ∃ B : Matrix (Fin (2*m)) (Twin m) ℤ,
      binM (2*m) (twinNode (m := m) t) * B = denom k • 1 ∧
      B * binM (2*m) (twinNode (m := m) t) = denom k • 1 := by
  obtain ⟨D⟩ := twin_newton t h hk false (fun _ => false)
  have hB : binM (2*m) (twinNode (m := m) t) * (D.U * D.B) = denom k • 1 := by
    rw [← Matrix.mul_assoc, D.factor, D.right]
  exact ⟨_, hB, reverse_scaled_inverse (twinEquiv m) (denom_pos k).ne' hB⟩

end OAI.NumberTheory.RankCircuits.Pas
