module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Grid.Deck

/-!
# Two toggles extend a deck of low-weight cards
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Modular.Grid

variable {K : Type} [Field K]

private theorem fits_cards {ι : Type} [Fintype ι] {m : ℝ}
    (hm : 2 ≤ m) (h : Fits ι (m-1)) : Fits (ι ⊕ Bool) m := by
  rw [fits_iff, Fintype.card_sum, Nat.cast_add]
  have hi := fits_iff.mp h
  have hb := fits_iff.mp (Fits.bool.mono (show 1 ≤ m-1 by linarith))
  calc
    _ ≤ (2 : ℝ)^(m-1) * (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
    _ = _ := by rw [← Real.rpow_add (by norm_num), sub_add_cancel]

variable {α : Type}

theorem slot [CharZero K] {P : Set (α → K)} {t v : α → K} {L C m B : ℝ}
    (hm : 2 ≤ m) (hL : 2 ≤ L) (hC : 1 ≤ C)
    (any : ∀ f, Paid P f C)
    (bits : ∀ x ∈ P, ∀ a, Bits (x a) C)
    (ht : ∀ a, Bits (t a) C)
    (cheap : Paid P v (m-1)) (hv : ∀ a, Bits (v a) B)
    (err : ∀ a, Error (t a - v a) (-4*(L*C))) :
    Nonempty (Deck L P t C m) := by
  classical
  obtain ⟨p, z, hp, eq⟩ := Toggle.decompose (L := L*C) (by nlinarith)
    (fun a => (ht a).mono (by nlinarith)) hv err
  obtain ⟨ι, _, x, c, hx, size, repr⟩ := cheap
  refine ⟨{
    J := ι ⊕ Bool
    v := Sum.elim (fun i _ => x i) p
    w := Sum.elim (fun _ => 0) (fun _ => C)
    fits := fits_cards hm size
    tri := ?_
    side := ?_
    paid := ?_
    gen := ?_
    bits := bits
  }⟩
  · rintro (i|j)
    · refine ⟨fun k => if k = .inl i then 1 else 0, by simp, ?_, fun a => ?_⟩
      · intro k nz ne; simp [ne] at nz
      · simp
    · obtain ⟨b, prop⟩ := (hp j).prop true false
      rw [sub_eq_iff_eq_add] at prop
      refine ⟨Sum.elim (fun i => b*c i) (fun l => if l = j then 1 else 0), by simp,
        ?_, fun a => ?_⟩
      · rintro (i|l) nz ne
        · exact (show 0 < C by linarith)
        · simp only [ne_eq, Sum.inr.injEq] at ne
          simp [ne] at nz
      · simp [Fintype.sum_sum_type, prop, repr, Finset.mul_sum, ← mul_assoc]
  · rintro (i|j) s a
    · simpa using (bits _ (hx i) a).side s
    · exact ((hp j).side s a).mono (show -(L*C) ≤ C-L*C by linarith)
  · rintro (i|j) s
    · exact Paid.one (hx i)
    · exact any _
  · refine ⟨Sum.elim (fun _ => 0) z, fun a => ?_⟩
    rw [eq]
    simp [Fintype.sum_sum_type]

variable {β X : Type} {A : Format X α} {B : Format X β}
  {t : α → K} {u : β → K}

private theorem paid_atoms {r : ℝ} (h : Rank A t B u r) :
    Paid (atoms A B u) t r := by
  obtain ⟨ι, _, g, z, hf, hg, rfl⟩ := h
  exact ⟨ι, inferInstance, fun i => (g i).apply u, z,
    fun i => ⟨g i, hg i, rfl⟩, hf, by simp⟩

open Filter

variable [NumberField K] [Finite X] [Finite α] [Finite β]

/-- Each sufficiently large block gets a deck with prescribed slope
and overhead rate. -/
theorem block {L C r : ℝ}
    (h : Relation A t B u) (hu : u ≠ 0)
    (hL : 2 ≤ L) (hr : 0 < r) (hC : 1 ≤ C)
    (size : Fits α C) (ht : ∀ a, Bits (t a) C)
    (fits : Fits β (C/2)) (bit : ∀ a, Bits (u a) (C/2)) :
    ∀ᶠ n : ℕ in atTop, Nonempty (Deck L
      (atoms (A.pow n) (B.pow n) (tpow u n))
      (tpow t n) (C*n) (r*n)) := by
  have hLp : 0 < L := by linarith
  have hCp : 0 < C := by linarith
  obtain ⟨b, hb, e⟩ := h (4*L*C) (by positivity) (r/4) (by positivity)
  filter_upwards [e, Gates.eventually_boolean X K hb.le (show 0 < r/4 by positivity),
    slack hr 2, slack hCp 1] with n hn dig hm base
  rw [zero_mul, zero_add] at hm base
  obtain ⟨ι, _, g, hf, hg, err⟩ := approx_iff.mp hn
  let v := ∑ i, (g i).apply (tpow u n)
  -- As in Relation.soft; we also need some bit bound on this vector.
  have cheap : Rank (A.pow n) v (B.pow n) (tpow u n) (r/4*n + r/4*n) := by
    refine Rank.sum_const (fun i => ?_) hf
    obtain ⟨κ, _, g', z, hf', hg', he⟩ := dig (g i) (hg i)
    exact ⟨κ, inferInstance, g', z, hf', hg', he _⟩
  have bound (a) : Bits (v a) (r/4*n + (C/2*n + (Nat.card X * (b*n) + C/2*n))) := by
    rw [show v a = _ from Finset.sum_apply ..]
    exact Bits.sum (cost := fun _ => _)
      (fun i _ => (hg i).apply_bits (fits.pow _) (bits_tpow bit _) a) (hf.total _)
  apply slot hm hL base _ _ (bits_tpow ht _) (paid_atoms (cheap.mono (by linarith))) bound
  · exact fun a => (err a).mono (le_of_eq (by ring))
  · exact fun _ => paid_atoms (Rank.any (tpow_ne_zero hu _) (size.pow _))
  · rintro _ ⟨_, bool, rfl⟩ a
    exact (bool.apply_bits (fits.pow _) (bits_tpow bit _) a).mono (by linarith)

end OAI.NumberTheory.Langlands.Tensor.Modular.Grid
