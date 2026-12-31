module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Selecting and numbering letters for integer packing

Elementary finite bookkeeping:

* `packet`: choose digits with total information in a factor-two
  target and with low error
* `label_pool`: pick many tests with distinct letters
* `index_word`: CRT masking code
* `exists_radix`: second grid size, exact letter divisibilities
* `cluster`: concentrate a slot at a finer scale

Used after passing to a trajectory.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Real Finset

variable {ι : Type*}

/-- If the letter pool has enough total **score**, we can
carve out a packet about a given size with nonnegative score.
Score can penalize errors. -/
theorem packet [Fintype ι] (len score : ι → ℝ) (cap : ℝ) (hc : 0 < cap)
    (small : ∀ i, len i ≤ cap / 2) (penalty : ∀ i, score i ≤ len i)
    (enough : cap ≤ ∑ i, score i) :
    ∃ (m : ℕ) (g : Fin m → ι), 0 < m ∧ Function.Injective g ∧
      (∑ i, len (g i)) ∈ Set.Icc (cap / 2) cap ∧ 0 ≤ ∑ i, score (g i) := by
  classical
  let candidates := univ.filter fun s : Finset ι => ∑ i ∈ s, len i ≤ cap
  have mem s : s ∈ candidates ↔ ∑ i ∈ s, len i ≤ cap := by simp [candidates]
  have emp := (mem ∅).mpr (by simpa using hc.le)
  obtain ⟨s, hs, hmax⟩ := candidates.exists_max_image
    (fun s => ∑ i ∈ s, score i) ⟨_, emp⟩
  have hpos : cap/2 ≤ ∑ i ∈ s, len i := by
    by_contra! h
    have outside : ∑ i ∈ sᶜ, score i ≤ 0 := by
      apply sum_nonpos
      intro i hi
      have hi' := mem_compl.mp hi
      have hm := hmax (insert i s) ((mem _).mpr (by rw [sum_insert hi']; linarith [small i]))
      rw [sum_insert hi'] at hm
      linarith
    have le : ∑ i ∈ s, score i ≤ ∑ i ∈ s, len i := sum_le_sum fun i _ => penalty i
    rw [← s.sum_add_sum_compl] at enough
    linarith
  let e := (Fintype.equivFin s).symm
  have : Nonempty s := by
    by_contra! hem
    have : s = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => isEmptyElim (⟨i, hi⟩ : s)
    rw [this, sum_empty] at hpos
    linarith
  have sumEq (f : ι → ℝ) : ∑ i, f (e i) = ∑ i ∈ s, f i :=
    (e.sum_comp (fun i => f i)).trans (sum_attach s f)
  refine ⟨_, fun i => (e i : ι), Fintype.card_pos,
    Subtype.val_injective.comp e.injective, ?_⟩
  rw [sumEq, sumEq]
  exact ⟨⟨hpos, (mem _).mp hs⟩, by simpa using hmax _ emp⟩

/-- Select many tests with distinct labels from letter-lightness. -/
lemma label_pool {α : Type*} [DecidableEq α] (label : ι → α) (w : ι → ℝ)
    (q : Finset ι) (c : ℝ) (hc : 0 < c)
    (light : ∀ j ∈ q, (∑ i ∈ q with label i = label j, w i) ≤ c)
    (m : ℕ) (mass : (m:ℝ)*c ≤ ∑ i ∈ q, w i) :
    ∃ f : Fin m → ι, (∀ i, f i ∈ q) ∧ Function.Injective (fun i => label (f i)) := by
  let s := q.image label
  have hm : m ≤ Fintype.card s := by
    suffices (m:ℝ) ≤ (s.card : ℝ) by
      rw [Fintype.card_coe]
      exact_mod_cast this
    apply le_of_mul_le_mul_right _ hc
    refine mass.trans ?_
    rw [← sum_fiberwise_of_maps_to (show ∀ i ∈ q, label i ∈ s from fun _ => mem_image_of_mem _),
      ← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact light j hj
  let g : Fin m → s := fun i => (Fintype.equivFin _).symm (Fin.castLE hm i)
  have (i : Fin m) := mem_image.mp (g i).property
  choose f hf he using this
  refine ⟨f, hf, ?_⟩
  intro i j h
  dsimp only at h
  rw [he, he] at h
  exact Fin.castLE_injective hm ((Fintype.equivFin _).symm.injective (Subtype.ext h))

/-- CRT integer realizing arbitrary actual digits. -/
lemma index_word [Fintype ι] (f : ι → Nat.Primes) (hf : Function.Injective f)
    (v : ∀ i, ZMod (f i)) :
    ∃ a : ℕ, a < ∏ i, (f i).val ∧ ∀ i, (a : ZMod (f i)) = v i := by
  let a := Nat.chineseRemainderOfFinset (fun i => (v i).val) (fun i => (f i).val) univ
    (fun i _ => (f i).property.ne_zero)
    (fun i _ j _ hij => (Nat.coprime_primes (f i).property (f j).property).mpr <|
      fun h => hij (hf (Subtype.ext h)))
  refine ⟨a, Nat.chineseRemainderOfFinset_lt_prod .., fun i => ?_⟩
  have : NeZero (f i).val := ⟨(f i).property.ne_zero⟩
  simpa using (ZMod.natCast_eq_natCast_iff ..).mpr (a.property i (mem_univ _))

/-- Another comparable grid, with one clean digit at each letter. -/
lemma exists_radix [Fintype ι] (f : ι → Nat.Primes) (hf : Function.Injective f)
    (h : ∀ i, 2 < (f i).val) (N : ℕ) (hN : (∏ i, (f i).val) ≤ N) :
    ∃ m : ℕ, N ≤ m ∧ m ≤ 2*N ∧ ∀ i, (f i).val ∣ m ∧
      (m / (f i).val).Coprime (f i).val := by
  classical
  let p := ∏ i, (f i).val
  have hp : 0 < p := prod_pos fun i _ => (f i).property.pos
  obtain ⟨k, h1, h2⟩ := exists_nat_pow_near
    (show 1 ≤ N/p by rwa [Nat.le_div_iff_mul_le hp, one_mul]) (show 1 < 2 by decide)
  refine ⟨2 ^ (k+1) * p, ((Nat.div_lt_iff_lt_mul hp).mp h2).le, ?_, fun i => ?_⟩
  · rw [pow_succ', mul_assoc]
    gcongr
    exact (Nat.le_div_iff_mul_le hp).mp h1
  · unfold p
    rw [←univ.prod_erase_mul _ (mem_univ i), ←mul_assoc, Nat.mul_div_cancel _ (f i).property.pos]
    refine ⟨dvd_mul_left _ _, Nat.Coprime.mul_left ?_ (Nat.Coprime.prod_left fun j hj => ?_)⟩
    · exact Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two
        (f i).property).mpr (h i).ne)
    · exact (Nat.coprime_primes (f j).property (f i).property).mpr fun e =>
        (mem_erase.mp hj).1 (hf (Subtype.ext e))

/-- A narrow window retaining mass from an interval. -/
lemma cluster (T : ℝ) (g w : ι → ℝ) (q : Finset ι)
    (slot : ∀ i ∈ q, g i ∈ Set.Ico T (T+1))
    (n : ℕ) (hn : 0 < n) :
    ∃ G ∈ Set.Icc T (T+1), ∃ r ⊆ q,
      (∀ i ∈ r, |g i - G| ≤ 1 / n) ∧ ∑ i ∈ q, w i ≤ n * ∑ i ∈ r, w i := by
  let b i := ⌊(g i - T)*n⌋₊
  let s j := q.filter (fun i => b i = j)
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have floorle i (hi : i ∈ q) : (b i : ℝ) ≤ (g i - T)*n :=
    Nat.floor_le (mul_nonneg (sub_nonneg.mpr (slot i hi).1) np.le)
  have hb i (hi : i ∈ q) : b i ∈ range n := by
    rw [mem_range, ← Nat.cast_lt (α:=ℝ)]
    exact (floorle i hi).trans_lt
      (mul_lt_of_lt_one_left np (by linarith [(slot i hi).2]))
  obtain ⟨j, jr, hj⟩ := (range n).exists_max_image
    (fun j => ∑ i ∈ s j, w i) ⟨_, mem_range.mpr hn⟩
  have frac : (j:ℝ) / n ≤ 1 :=
    (div_le_one np).mpr (Nat.cast_le.mpr (mem_range.mp jr).le)
  refine ⟨T + j / n, ⟨le_add_of_nonneg_right (by positivity), by linarith⟩,
    s j, filter_subset .., ?_, ?_⟩
  · intro i hi
    obtain ⟨hq, rfl⟩ := mem_filter.mp hi
    have : (g i - T)*n < b i + (1:ℝ) := Nat.lt_floor_add_one _
    apply abs_le.mpr
    constructor <;> field_simp <;> linarith [floorle i hq]
  · rw [← sum_fiberwise_of_maps_to hb]
    simpa using sum_le_card_nsmul _ _ _ hj

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
