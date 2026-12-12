module

public import OAI.NumberTheory.Transcendence.VolumeComparison.SortedPadding.Packets

/-!
# Padding: width and palette estimates

Constructing the *offer criterion* of SortedPadding for the standard order.
Related to and analogously to the cable estimates of Skip.

Credits and reference as in ApproximationWitness.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.SortedPadding

open OAI.NumberTheory.Transcendence.Schanuel.Presentation
open scoped Classical

variable {ι : Type} {X : Reg ι} {L : ℕ}

private lemma paid : ∀ i, L ^ width L X i ∣ Fintype.card (X i) :=
  fun _ => pow_padicValNat_dvd

private lemma reached {n : ℕ} {i : ι} (l : L ≠ 1)
    (h : L ^ n ∣ Fintype.card (X i)) :
    n ≤ width L X i :=
  (padicValNat_dvd_iff_le_of_ne_one l Fintype.card_ne_zero).mp h

lemma powered_width (h : Powered L X) (i : ι) :
    Fintype.card (X i) = L ^ width L X i := by
  apply Nat.dvd_antisymm _ (paid i)
  obtain ⟨n, hn⟩ := h i
  rw [hn]
  by_cases l : L = 1
  · simp [l]
  exact pow_dvd_pow _ (reached l (dvd_of_eq hn.symm))

lemma width_short (l : L ≤ 1) (i : ι) : width L X i = 0 := by
  rw [width, padicValNat.eq_zero_iff]
  interval_cases L <;> simp

private lemma fully (L : ℕ) (X Y : Reg ι) (i : ι) :
    width L X i + width L Y i + carry L i X Y = width L (X.prod Y) i := by
  apply Nat.add_sub_of_le
  by_cases l : L = 1
  · simp [width_short l.le]
  apply reached l
  change _ ∣ Fintype.card (X i × Y i)
  rw [Fintype.card_prod, pow_add]
  exact mul_dvd_mul (paid i) (paid i)

lemma inventory_card (L : ℕ) (i : ι) (b : Cable X) :
    (inventory L i b).card = width L X i := by
  induction b with
  | perm e b ih => rw [inventory, ih, width, width, Fintype.card_congr (e i)]
  | _ => simp [inventory, *, fully]

/-! ## The standard order -/

-- Analogously to Cable.ncard_supp_le (the bound there is for
-- realized sites at one index, and they can also include O).
private lemma compact (b : Cable X) :
    (greens b).card ≤ 2^b.depth := by
  induction b with
  | O | wire => simp [greens]
  | tensor b c ih jh =>
    rw [greens, Cable.depth, pow_succ, mul_two]
    refine (Finset.card_union_le ..).trans ((Nat.add_le_add ih jh).trans ?_)
    gcongr <;> simp
  | perm _ _ ih =>
    rw [greens, Cable.depth]
    exact ih.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

private lemma used {x : ℝ} (hx : x ≠ 0) (b : Cable X) (i : ι)
    (h : x ∈ inventory L i b) :
    ∃ t ∈ greens b, t i = x := by
  induction b with
  | O => simp [inventory, Multiset.mem_replicate, hx] at h
  | wire _ t =>
    exact ⟨t, by simp [greens], (Multiset.mem_replicate.mp h).2.symm⟩
  | tensor b c ih jh =>
    simp only [inventory, Multiset.mem_add, Multiset.mem_replicate, hx, and_false,
      or_false] at h
    rw [greens]
    rcases h with h|h
    · obtain ⟨t, ht, e⟩ := ih h
      exact ⟨_, Finset.mem_union_left _ ht, e⟩
    · obtain ⟨t, ht, e⟩ := jh h
      exact ⟨_, Finset.mem_union_right _ ht, e⟩
  | perm _ _ ih => exact ih h

private lemma green_bound (b : Cable X) {T : ℝ} (hb : b.Format L T)
    {t} (ht : t ∈ greens b) (i : ι) : |t i| ≤ T := by
  induction b with
  | O => simp [greens] at ht
  | wire =>
    simp only [greens, Finset.mem_singleton] at ht
    subst t
    exact hb.2 i
  | tensor _ _ ih jh =>
    rw [greens, Finset.mem_union] at ht
    exact ht.elim (ih hb.1) (jh hb.2)
  | perm _ _ ih => exact ih hb ht

private lemma standard_card (es : List (Cable X)) (i : ι) :
    ((standard L es).total i).card = width L X i * es.length := by
  unfold standard
  induction es <;> simp [*, inventory_card, mul_add, add_comm]

variable {d : EvaluationScale ι} {es : List (Cable X)} {n : ℕ}

/-- The dimension comparison needed both for the crew estimate and for DivPow. -/
lemma standard_dvd (t : Table d n es) (i : ι) :
    d.L ^ addendum d.L X (standard d.L es) i ∣ Fintype.card (X i) ^ n := by
  rw [addendum, standard_card]
  refine (pow_dvd_pow d.L ((Nat.sub_le ..).trans (Nat.mul_le_mul_left _ t.count))).trans ?_
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd (paid i) _

private lemma stocked (i : ι) (x : ℝ) (h : x ∈ (standard L es).total i) :
    ∃ t ∈ (standard L es).shelf, t i = x := by
  by_cases hx : x = 0
  · exact ⟨0, Finset.mem_insert_self .., hx.symm⟩
  change x ∈ (es : Multiset (Cable X)).bind (inventory L i) at h
  obtain ⟨b, hb, hx'⟩ := Multiset.mem_bind.mp h
  obtain ⟨t, ht, ht'⟩ := used hx b i hx'
  exact ⟨t, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨b, List.mem_toFinset.mpr hb, ht⟩), ht'⟩

lemma open_standard (t : Table d n es) :
    Open d (mark n) es (standard d.L es) where
  includes i b hb := List.single_le_sum (fun _ _ => Multiset.zero_le _)
    _ (List.mem_map_of_mem hb)
  shelf := stocked
  size := by
    have hg : (es.toFinset.biUnion greens).card ≤ es.toFinset.card * 2^n :=
      Finset.card_biUnion_le_card_mul _ _ _ fun b hb =>
        (compact b).trans (Nat.pow_le_pow_right (by decide)
          (t.stage b (List.mem_toFinset.mp hb)).depth)
    have hs := hg.trans (Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans t.count))
    refine (Finset.card_insert_le ..).trans ((Nat.add_le_add_right hs _).trans ?_)
    unfold mark
    omega
  price g hg i := by
    rcases Finset.mem_insert.mp hg with rfl|hg
    · simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) (mark n)) d.hk.le
    obtain ⟨b, hb, hg⟩ := Finset.mem_biUnion.mp hg
    have hn : n ≤ mark n := Nat.le_add_left ..
    exact green_bound b ((t.stage b (List.mem_toFinset.mp hb)).mono hn).format hg i
  crew := by
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ t.nonempty
    filter_upwards [(t.stage b hb).crew] with i h
    let D := d.L ^ addendum d.L X (standard d.L es) i
    let D' := Fintype.card (X i) ^ n
    have hD' : 0 < D' := pow_pos Fintype.card_pos _
    have dv : D ∣ D' := standard_dvd t i
    have hD := Nat.pos_of_dvd_of_pos dv hD'
    rw [← Nat.cast_pow]
    calc
      _ ≤ (d.step i)^2 * Real.log D' := mul_le_mul_of_nonneg_left
        (Real.log_le_log (Nat.cast_pos.mpr hD) (Nat.cast_le.mpr (Nat.le_of_dvd hD' dv))) (sq_nonneg _)
      _ ≤ n * (n * (d.R / d.k)^2 : ℝ) := by
        unfold D'
        rw [Nat.cast_pow, Real.log_pow, mul_left_comm]
        exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc, ← Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by unfold mark; omega)) (sq_nonneg _)
  trivial l i := Multiset.card_eq_zero.mp (by rw [standard_card, width_short l, zero_mul])

end OAI.NumberTheory.Transcendence.VolumeComparison.SortedPadding
