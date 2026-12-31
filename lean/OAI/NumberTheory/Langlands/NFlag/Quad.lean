module

public import OAI.NumberTheory.Langlands.NFlag.Cell

/-!
# Quadrilateral and triangle for natural flags

Paper 4's quadrilateral estimate via the sum-of-scores flag (twice the
paper's midpoint flag). We can build this by *insertion sort*. At each
stage insert the next cut from a descending chain into the sorted flag.
Pairing with any third cut can only improve since meets are supermodular.
Importantly, pairing with any cut still waiting to be inserted does not
change, so the total energy in the end is exactly known.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.NFlag

open Finset

variable {L : Type*} [Lattice L] [BoundedOrder L] {n m : ℕ}

def insertCut (F : NFlag n L) (x : L) : NFlag (n+1) L where
  ge i := F.ge i ⊔ F.ge (i-1) ⊓ x
  anti := fun _ _ h => sup_le_sup (F.anti h) (inf_le_inf (F.anti (by omega)) le_rfl)
  at_zero := by simp
  at_end := by simp [F.ge_eq_bot (by omega : n < n + 1 + 1)]

variable [Ranked L]
variable (F : NFlag n L) (G : NFlag m L)

theorem mass_insert (i : ℕ) (x : L) :
    mass ((F.insertCut x).ge (i+1)) =
    mass (F.ge (i+1)) + (mass (F.ge i ⊓ x) - mass (F.ge (i+1) ⊓ x)) := by
  have h := mass_sup_add_inf (F.ge (i+1)) (F.ge i ⊓ x)
  rw [← inf_assoc, inf_eq_left.mpr (F.anti i.le_succ)] at h
  dsimp [insertCut]
  linarith

theorem energy_insert (x : L) :
    (F.insertCut x).energy = F.energy + (mass x + 2 * F.slice x) := by
  simp only [energy_eq, mass_insert, add_mul, sum_add_distrib]
  congr 1
  · rw [sum_range_succ]
    simp
  rw [sum_sub_mul (fun i => mass (F.ge i ⊓ x))]
  simp only [at_zero, top_inf_eq, Nat.cast_zero, mul_zero, zero_add, mul_one, at_end,
    bot_inf_eq, mass_bot, zero_mul, sub_zero, slice, mul_sum]
  exact congrArg (mass x + ·) (sum_congr rfl fun _ _ => by push_cast; ring)

theorem slice_le_insert (x y : L) :
    F.slice y + mass (x ⊓ y) ≤ (F.insertCut x).slice y := by
  let row (i : ℕ) := mass (F.ge i ⊓ y)
  let part (i : ℕ) := mass (F.ge i ⊓ x ⊓ y)
  have h1 : ∑ i ∈ range (n+1), row (i+1) = F.slice y := by
    simp [row, slice, sum_range_succ]
  have h2 : ∑ i ∈ range (n+1), (part i - part (i+1)) = mass (x ⊓ y) := by
    rw [sum_range_sub']; simp [part]
  rw [← h1, ← h2, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let a := F.ge (i+1)
  let b := F.ge i ⊓ x
  refine le_trans ?_ (mass_mono (show (a ⊓ y) ⊔ (b ⊓ y) ≤ (a ⊔ b) ⊓ y from
    sup_le (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl)))
  have h := mass_sup_add_inf (a ⊓ y) (b ⊓ y)
  rw [inf_inf_inf_comm, inf_idem,
    show a ⊓ b = F.ge (i+1) ⊓ x by
      unfold a b; rw [← inf_assoc, inf_eq_left.mpr (F.anti i.le_succ)]] at h
  unfold row part
  linarith

theorem slice_insert_of_le {x y : L} (hy : y ≤ x) :
    (F.insertCut x).slice y = F.slice y + mass (x ⊓ y) := by
  have h (i : ℕ) : (F.insertCut x).ge (i+1) ⊓ y = F.ge i ⊓ y :=
    le_antisymm (inf_le_inf (sup_le (F.anti i.le_succ) inf_le_left) le_rfl)
      (le_inf (le_sup_of_le_right (inf_le_inf le_rfl hy)) inf_le_right)
  simp_rw [slice, h, inf_eq_right.mpr hy]
  rw [sum_range_succ']
  simp

/-- There exists a sum flag, with the energy and pairing inequalities. -/
theorem exists_sum : ∃ S : NFlag (n+m) L,
    S.energy = F.energy + G.energy + 2 * F.dot G ∧
    ∀ y, F.slice y + G.slice y ≤ S.slice y := by
  have h (k : ℕ) : ∃ S : NFlag (n+k) L,
      S.energy = F.energy + (∑ i ∈ range k, mass (G.ge (i+1)) * (2*i+1)) +
        2 * (∑ i ∈ range k, F.slice (G.ge (i+1))) ∧
      (∀ y, F.slice y + (∑ i ∈ range k, mass (G.ge (i+1) ⊓ y)) ≤ S.slice y) ∧
      (∀ y, y ≤ G.ge k → S.slice y = F.slice y + k * mass y) := by
    induction k with
    | zero => exact ⟨F, by simp⟩
    | succ k ih =>
      rcases ih with ⟨S, h1, h2, h3⟩
      refine ⟨S.insertCut (G.ge (k+1)), ?_, ?_, ?_⟩
      · rw [energy_insert, h1, h3 _ (G.anti k.le_succ), sum_range_succ,
          sum_range_succ (fun i => F.slice (G.ge (i+1)))]
        ring
      · intro y
        rw [sum_range_succ, ← add_assoc]
        exact le_trans (add_le_add (h2 y) le_rfl) (slice_le_insert ..)
      · intro y hy
        rw [slice_insert_of_le _ hy, inf_eq_right.mpr hy,
          h3 _ (hy.trans (G.anti k.le_succ))]
        push_cast; ring
  obtain ⟨S,h1,h2,_⟩ := h m
  rw [G.energy_eq]
  exact ⟨S,h1,h2⟩

variable {p q : ℕ} (H : NFlag p L) (J : NFlag q L)

private theorem dot_le_sum {s : ℕ} (S : NFlag s L)
    (h : ∀ y, F.slice y + G.slice y ≤ S.slice y) :
    F.dot H + G.dot H ≤ S.dot H := by
  rw [dot, dot, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => h _

theorem quadrilateral :
    F.cost G + H.cost J ≤ F.cost H + F.cost J + G.cost H + G.cost J := by
  obtain ⟨S, hS, hs⟩ := F.exists_sum G
  obtain ⟨T, hT, ht⟩ := H.exists_sum J
  have h := S.cost_nonneg T
  rw [cost, hS, hT, S.dot_comm] at h
  have h' := H.dot_le_sum J S T ht
  rw [H.dot_comm, J.dot_comm] at h'
  unfold cost
  linarith [F.dot_le_sum G H S hs, F.dot_le_sum G J S hs]


private def stretch (F : NFlag n L) (k : ℕ) (hk : 0 < k) : NFlag (k*n) L where
  ge
    | 0 => ⊤
    | i+1 => F.ge (i/k + 1)
  anti := by
    rintro (_|i) (_|j) h
    · exact le_rfl
    · exact le_top
    · omega
    · exact F.anti (Nat.add_le_add_right (Nat.div_le_div_right (Nat.le_of_succ_le_succ h)) _)
  at_zero := rfl
  at_end := by simp [Nat.mul_div_cancel_left _ hk]

private theorem sum_stretch (f : ℕ → ℝ) (k : ℕ) (hk : 0 < k) :
    ∑ i ∈ range (k*n), f (i/k) = k * (∑ i ∈ range n, f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    calc
      _ = ∑ _i ∈ range k, f n := sum_congr rfl fun i hi => by
        rw [Nat.mul_add_div hk, Nat.div_eq_of_lt (mem_range.mp hi), Nat.add_zero]
      _ = _ := by simp

private theorem dot_stretch (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    (F.stretch r hr).dot (G.stretch s hs) = s * (r * F.dot G) := by
  have step (x : L) : (F.stretch r hr).slice x = r * F.slice x :=
    sum_stretch (fun i => mass (F.ge (i+1) ⊓ x)) r hr
  refine (sum_stretch (n := m) (fun j => (F.stretch r hr).slice (G.ge (j+1))) s hs).trans ?_
  simp_rw [step, ← mul_sum]
  rfl

private theorem weighted (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    (r : ℝ) * s * F.cost G ≤ (r + (s : ℝ)) * (r * F.cost H + s * G.cost H) := by
  obtain ⟨S,hS,hslice⟩ := (F.stretch r hr).exists_sum (G.stretch s hs)
  let T := H.stretch (r+s) (by omega)
  have h := S.cost_nonneg T
  rw [cost, hS] at h
  have h' := (F.stretch r hr).dot_le_sum (G.stretch s hs) T S hslice
  unfold T energy at h
  unfold T at h'
  simp only [dot_stretch, Nat.cast_add] at h h'
  unfold cost energy
  linarith

private theorem triangle_aux {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ r s : ℕ, 0 < r → 0 < s →
      (r : ℝ) * s * c^2 ≤ (r + (s : ℝ)) * (r * a^2 + s * b^2)) :
    c ≤ a + b := by
  by_contra! hlt
  have hc : 0 < c := by linarith
  let d := c - (a+b)
  have hd : 0 < d := sub_pos.mpr hlt
  obtain ⟨k,hk⟩ := exists_nat_gt (c/d)
  replace hk := (div_lt_iff₀ hd).mp hk
  have kp : 0 < (k : ℝ) := pos_of_mul_pos_left (hc.trans hk) hd.le
  let s := ⌊k * a / c⌋₊ + 1
  have sp : 0 < s := Nat.succ_pos _
  have h1 : k * a < s * c := by
    rw [← div_lt_iff₀ hc]
    simpa [s] using Nat.lt_floor_add_one (k*a/c)
  have h2 : k * b < ((k:ℝ)-s) * c := by
    have u : (s:ℝ)-1 ≤ k * a / c := by
      simpa [s] using Nat.floor_le (div_nonneg (mul_nonneg kp.le ha) hc.le)
    unfold d at hk
    linarith [(le_div_iff₀ hc).mp u]
  have sk' : (s:ℝ) < k := sub_pos.mp (pos_of_mul_pos_left
    ((mul_nonneg kp.le hb).trans_lt h2) hc.le)
  have sk : s < k := by exact_mod_cast sk'
  have h3 := h (k-s) s (by omega) sp
  rw [Nat.cast_sub sk.le, sub_add_cancel] at h3
  have p1 := pow_lt_pow_left₀ h1 (mul_nonneg kp.le ha) (by decide : (2:ℕ) ≠ 0)
  have p2 := pow_lt_pow_left₀ h2 (mul_nonneg kp.le hb) (by decide : (2:ℕ) ≠ 0)
  have sp' : (0:ℝ) < s := by exact_mod_cast sp
  linarith only [mul_lt_mul_of_pos_left p1 (sub_pos.mpr sk'), mul_lt_mul_of_pos_left p2 sp',
    mul_le_mul_of_nonneg_left h3 kp.le]

theorem d2_triangle : F.d2 H ≤ F.d2 G + G.d2 H := by
  rw [G.d2_comm H]
  apply triangle_aux (F.d2_nonneg _) (H.d2_nonneg _)
  intro r s hr hs
  simpa only [d2_sq] using F.weighted H G r s hr hs

end OAI.NumberTheory.Langlands.NFlag

