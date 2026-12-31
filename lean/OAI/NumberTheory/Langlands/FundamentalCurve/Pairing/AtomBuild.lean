module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Atoms
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Place.PlaceOps

/-!
# Building the atoms

Split with independent balanced coins, then merge rows.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open Shadow

variable {G : Ground} {k W : Type} [Field k] {P : Pool W}
  {A : Arena G} (d : Model k P) (s : Scores A d.R)

open Cardinal in
theorem coins [s.Play d] (h : d.HasCoin s) :
    ∃ (r : ℕ ↪ P.I) (x : ℕ → d.R), ∀ n,
      x n ∈ d.onWord {r n} ∧ IsIdempotentElem (x n) ∧ s.Clear (x n) ∧
      s.rank (x n) = 1/2 ∧ s.rank (1-x n) = 1/2 := by
  obtain ⟨i, a, hmem, he, hc, hr, hr'⟩ := h
  have : #ℕ ≤ #{j | P.wire j = P.wire i} := by
    rw [mk_nat, P.fiber]
    exact (aleph0_lt_continuum.trans P.large).le
  obtain ⟨j⟩ := (le_def _ _).mp this
  choose p hp _ using fun n => Place.exists_swap (j n).property.symm
  refine ⟨⟨fun n ↦ j n, Subtype.val_injective.comp j.injective⟩,
    fun n ↦ d.move (p n) a, fun n ↦ ⟨?_, he.map _, (s.pres_move _).clear hc, ?_, ?_⟩⟩
  · change _ ∈ d.onWord {(j n).val}
    rw [← hp n]
    have h' := d.move_mem (p n) hmem
    rw [Finset.map_singleton] at h'
    exact h'
  · rw [(s.pres_move _).rank, hr, mul_one]
  · simpa only [map_sub, map_one, hr', mul_one] using (s.pres_move (p n)).rank (1-a)

theorem exists_atoms [s.Play d] (h : d.HasCoin s) (hm : d.Reshuffle s) :
    ∃ i a, Atoms d s i a := by
  obtain ⟨r, x, hx⟩ := coins d s h
  let t (n j : ℕ) := if j % 2 = 0 then x n else 1-x n
  let c : ℕ → ℕ → d.R := Nat.rec
    (fun j => if j = 0 then 1 else 0)
    (fun n p j => p (j/2) * t n j)
  have z j : c 0 j = if j = 0 then 1 else 0 := rfl
  have suc n j : c (n+1) j = c n (j/2) * t n j := rfl
  let J n := (Finset.range n).map r
  have dj n : Disjoint (J n) {r n} := by simp [J]
  have tmem n j : t n j ∈ d.onWord {r n} := by
    unfold t
    split
    · exact (hx n).1
    · exact sub_mem (one_mem _) (hx n).1
  have mem n j : c n j ∈ d.onWord (J n) := by
    induction n generalizing j with
    | zero => rw [z]; split <;> simp
    | succ n ih =>
      rw [suc]
      refine mul_mem (d.mono ?_ (ih (j/2))) (d.mono ?_ (tmem n j))
      · exact Finset.map_subset_map.mpr (Finset.range_mono n.le_succ)
      · simp [J, Finset.singleton_subset_iff]

  obtain ⟨i, f, hf, hf'⟩ := hm _ (Set.countable_range r)
  refine ⟨i, fun n j => f (c n j), ⟨by simp [z], ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro n j
    rw [← map_add, suc, suc, show (2*j)/2 = j by omega,
      show (2*j+1)/2 = j by omega, ← mul_add]
    simp [t]
  · have tm n j k : t n j * t n k = if j%2 = k%2 then t n j else 0 := by
      unfold t
      split_ifs <;> try omega
      all_goals simp [mul_sub, sub_mul, (hx n).2.1.eq]
    have cm n j k : c n j * c n k = if j = k then c n j else 0 := by
      induction n generalizing j k with
      | zero =>
        rw [z, z]; split_ifs <;> try omega
        all_goals simp
      | succ n ih =>
        have he := d.commute (tmem n j) (mem n (k/2)) (dj n).symm
        rw [suc, suc, he.mul_mul_mul_comm, ih, tm]
        split_ifs <;> try omega
        all_goals simp
    intro n j k
    rw [← map_mul, cm]
    split <;> simp
  · intro n j
    refine hf' _ ?_ _ (mem n j)
    intro a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ha
    exact ⟨_, rfl⟩
  · intro n j
    apply hf.clear
    induction n generalizing j with
    | zero => rw [z]; split; exact s.clear_one; exact s.clear_zero
    | succ n ih =>
      rw [suc]
      refine (ih _).mul ?_
      unfold t
      split
      · exact (hx n).2.2.1
      · exact s.clear_one.sub (hx n).2.2.1
  · intro n j
    rw [hf.rank, mul_one]
    induction n generalizing j with
    | zero => rw [pow_zero]; exact s.rank_le_one _
    | succ n ih =>
      have hr : s.rank (t n j) = 1/2 := by
        unfold t; split; exact (hx n).2.2.2.1; exact (hx n).2.2.2.2
      rw [suc, (s.tensorPair (mem n _) (tmem n _) (dj n)).rank, pow_succ, hr]
      exact mul_le_mul_of_nonneg_right (ih _) (by norm_num)

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
