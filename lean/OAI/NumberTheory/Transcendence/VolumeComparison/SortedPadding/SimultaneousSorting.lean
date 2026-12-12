module

public import OAI.NumberTheory.Transcendence.VolumeComparison.SortedPadding.Packets
import OAI.NumberTheory.Transcendence.VolumeComparison.SortedPadding.Width
import OAI.NumberTheory.Transcendence.VolumeComparison.SortedPadding.Sorting

/-!
# Padding: simultaneous sorting and the claim

For each position in the desired sorted pad spectra, there is
a tuple of temperatures (one for each cable). We bucket by
these tuples, using through-index choices, and take a register
for each possible bucket. Thus the register contents can be
read in the desired sorted order simultaneously for each cable
(which buckets are active and which order to use can vary with
index).

Credits and reference as in ApproximationWitness.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.SortedPadding

open OAI.NumberTheory.Transcendence.Schanuel.Presentation
open scoped Classical

variable {ι : Type} {X : Reg ι}

/-! ## Bucketing -/

lemma ordered (d : ℕ) (μ : Multiset ℝ) (hd : μ.card = d) :
    ∃ t : Fin d → ℝ, Monotone t ∧ (∑ k, ({t k} : Multiset ℝ)) = μ := by
  let l := μ.sort (· ≤ ·)
  rw [← (show l.length = d from (Multiset.length_sort _).trans hd)]
  exact ⟨l.get,
    (μ.pairwise_sort _).sortedLE.monotone_get,
    (Fin.sum_univ_fun_getElem l _).trans <|
      (Multiset.sum_map_singleton (l : Multiset ℝ)).trans (μ.sort_eq _)⟩

open Finset in
lemma bucket {E : Type 1} {W : Type} [Fintype (E → W)]
    (temp : W → ℝ) (d : ℕ) (μ : E → Multiset ℝ)
    (hd : ∀ e, (μ e).card = d)
    (ht : ∀ e, ∀ x ∈ μ e, ∃ y, temp y = x) :
    ∃ (w : (E → W) → ℕ) (key : (E → W) → ℝ),
      (∑ z, w z) = d ∧
      (∀ e, (∑ z, Multiset.replicate (w z) (temp (z e))) = μ e) ∧
      ∀ z z', key z ≤ key z' → 0 < w z → 0 < w z' →
        ∀ e, temp (z e) ≤ temp (z' e) := by
  choose t hm he using fun e => ordered d (μ e) (hd e)
  have entry (k : Fin d) (e) : t e k ∈ μ e := by
    rw [← he, Multiset.mem_sum]
    exact ⟨k, mem_univ _, Multiset.mem_singleton_self _⟩
  choose q hq using fun k e => ht e _ (entry k e)
  let w (z) := #{k | q k = z}
  have rep (z) : ∃ a : ℝ, 0 < w z → ∃ k, q k = z ∧ (k.val : ℝ) = a := by
    by_cases h : 0 < w z
    · obtain ⟨k, hk⟩ := card_pos.mp h
      exact ⟨_, fun _ => ⟨k, (mem_filter.mp hk).2, rfl⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose key rep using rep
  refine ⟨w, key, ?_, ?_, ?_⟩
  · simpa [w] using sum_card_fiberwise_eq_card_filter univ univ q
  · intro e
    simpa only [sum_const, Multiset.nsmul_singleton, hq, he] using
      sum_fiberwise' univ q (fun z => ({temp (z e)} : Multiset ℝ))
  · intro z z' h hz hz' e
    obtain ⟨k, rfl, ek⟩ := rep z hz
    obtain ⟨k', rfl, ek'⟩ := rep z' hz'
    rw [hq, hq]
    rw [← ek, ← ek'] at h
    exact hm e (Nat.cast_le.mp h)

/-! ## Interface for installing slots -/

variable {L : ℕ} {es : List (Cable X)} {o : Order ι}

lemma depth (l : List (Slot X)) (b : Cable X) :
    (pad l b).depth = l.length := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    change max 0 (pad l b).depth + 1 = _
    simp [ih]

lemma format {T : ℝ} (l : List (Slot X)) (b : Cable X)
    (h : ∀ s ∈ l, Powered L s.reg ∧ ∀ i, |s.temp b i| ≤ T) :
    (pad l b).Format L T := by
  induction l with
  | nil => trivial
  | cons s l ih =>
    exact ⟨h s (List.mem_cons_self ..), ih fun t ht => h t (List.mem_cons_of_mem _ ht)⟩

lemma install (l : List (Slot X)) (len : l.length = o.shelf.card ^ es.toFinset.card)
    (power : ∀ s ∈ l, Powered L s.reg)
    (shelf : ∀ b ∈ es, ∀ s ∈ l, s.temp b ∈ o.shelf)
    (sort : ∀ i, ∀ s ∈ l, ∀ s' ∈ l,
      s.key i ≤ s'.key i →
      0 < width L s.reg i → 0 < width L s'.reg i →
      ∀ b ∈ es, s.temp b i ≤ s'.temp b i)
    (meet : ∀ i, ∀ b ∈ es, inventory L i b + added L l i b = o.total i)
    (size : ∀ i, Fintype.card (reg l i) = L ^ addendum L X o i) :
    ∃ p, WillFill L es o p := by
  let ok (b c : Cable X) (π : ∀ i, Equiv.Perm (X i × reg l i)) :=
    ∀ step i, ((b.tensor (pad l b)).perm (Y := X.prod (reg l)) π).layout step i =
      (c.tensor (pad l c)).layout step i
  refine ⟨⟨l, fun b c => Classical.epsilon (ok b c)⟩, ?_⟩
  rintro d n m rfl t r
  have few : l.length ≤ budget n m := by
    rw [len]
    refine le_trans ?_ (Nat.le_add_right ..)
    exact (Nat.pow_le_pow_left (Nat.le_succ_of_le r.size) _).trans <|
      Nat.pow_le_pow_right (by omega) ((List.toFinset_card_le _).trans t.count)
  have money : d.crew m (reg l) := by
    filter_upwards [r.crew] with i h
    rw [size, Nat.cast_pow]
    exact h
  have budgeted : m ≤ budget n m := Nat.le_add_left ..
  have ratio := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr budgeted) d.hk.le
  have stage (b) (hb : b ∈ es) : d.Stage (budget n m) (pad l b) :=
    ⟨money.more budgeted,
      format l b fun s hs => ⟨power s hs, fun i => (r.price _ (shelf b hb s hs) i).trans ratio⟩,
      (depth l b).trans_le few⟩
  refine ⟨few, shelf, sort, meet, size, stage, ?_, fun s hs => powered_width (power s hs)⟩
  intro b hb c hc
  have f (b) (h) := ((t.stage b h).tensor (stage b h)).format
  change ok b c (Classical.epsilon _)
  exact Classical.epsilon_spec (same_layout l b c (f b hb) (f c hc)
    (fun i => (meet i b hb).trans (meet i c hc).symm))

lemma reg_card (l : List (Slot X)) (i : ι) :
    Fintype.card (reg l i) = (l.map fun s => Fintype.card (s.reg i)).prod := by
  induction l with
  | nil =>
    change Fintype.card Unit = 1
    simp
  | cons s l ih =>
    change Fintype.card (s.reg i × reg l i) = _
    simp [ih]

lemma rack (w : ι → ℕ) (h : L ≤ 1 → ∀ i, w i = 0) :
    ∃ X : Reg ι, (∀ i, Fintype.card (X i) = L ^ w i) ∧ ∀ i, width L X i = w i := by
  have : ∀ i, NeZero (L ^ w i) := by
    intro i
    constructor
    by_cases l : L ≤ 1
    · simp [h l]
    · exact pow_ne_zero _ (by omega)
  -- As OAI.NumberTheory.Transcendence.Schanuel.Window.rack
  let X := Reg.mkOf (fun i => Fin (L ^ w i))
  have card (i) : Fintype.card (X i) = L ^ w i := Fintype.card_fin _
  refine ⟨X, card, fun i => ?_⟩
  by_cases l : L ≤ 1
  · rw [width_short l, h l]
  · have hx : Powered L X := fun j => ⟨_, card j⟩
    exact Nat.pow_right_injective (by omega : 2 ≤ L) ((powered_width hx i).symm.trans (card i))

/-! ## Construction -/

variable {d : EvaluationScale ι} {n m : ℕ}

open Finset in
lemma exists_pack (r : Open d m es o) :
    ∃ p, WillFill d.L es o p := by
  -- Bucket the sorted pads, at each index.
  let μ (i) (e : es.toFinset) := o.total i - inventory d.L i e.val
  let readout (i : ι) (t : o.shelf) := t.val i
  have num (i e) : (μ i e).card = addendum d.L X o i := by
    unfold μ
    rw [Multiset.card_sub (r.includes _ _ (List.mem_toFinset.mp e.property)),
      inventory_card, addendum]
  have entries (i e) : ∀ x ∈ μ i e, ∃ t, readout i t = x := by
    intro x hx
    obtain ⟨t, ht, eq⟩ := r.shelf i x (Multiset.mem_of_le (Multiset.sub_le_self ..) hx)
    exact ⟨⟨t, ht⟩, eq⟩
  choose w key sum_w represents sorted using fun i =>
    bucket (readout i) _ (μ i) (num i) (entries i)
  -- Now work with whole sequences again: allocate one register
  -- for each possible bucket.
  have small (z) (l : d.L ≤ 1) (i) : w i z = 0 := by
    have a := single_le_sum (f := w i) (fun _ _ => Nat.zero_le _) (mem_univ z)
    simpa [sum_w, addendum, r.trivial l] using a
  choose G card widths using fun z => rack _ (small z)
  let slot (z : es.toFinset → o.shelf) : Slot X :=
    ⟨G z, (fun b => if hb : b ∈ es.toFinset then (z ⟨b, hb⟩).val else 0), (fun i => key i z)⟩
  refine install (univ.toList.map slot) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.length_map, length_toList, card_univ, Fintype.card_fun,
      Fintype.card_coe]
  · intro s hs i
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hs
    exact ⟨_, card z i⟩
  · intro b hb s hs
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hs
    simp only [slot, dite_eq_left (List.mem_toFinset.mpr hb)]
    exact (z _).property
  · intro i s hs s' hs' h a a' b hb
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hs
    obtain ⟨z', -, rfl⟩ := List.mem_map.mp hs'
    simp only [slot, widths] at a a'
    simp only [slot, dite_eq_left (List.mem_toFinset.mpr hb)]
    exact sorted i z z' h a a' _
  · intro i b hb
    rw [added, List.map_map, sum_map_toList]
    simp only [Function.comp_apply, slot, dite_eq_left (List.mem_toFinset.mpr hb), widths]
    exact (congrArg (inventory d.L i b + ·)
      (represents i ⟨b, List.mem_toFinset.mpr hb⟩)).trans (add_tsub_cancel_of_le (r.includes i b hb))
  · intro i
    rw [reg_card, List.map_map, prod_map_toList]
    simp only [Function.comp_apply, slot, card, prod_pow_eq_pow_sum, sum_w]

lemma pads (t : Table d n es) (r : Open d m es o) :
    Filled d (budget n m) es o (pack d.L es o) :=
  (Classical.epsilon_spec (exists_pack r) : WillFill d.L es o (pack d.L es o)) d n m rfl t r

public theorem claim_proof : Claim where
  open_standard := open_standard
  filled := pads
  div {ι X d n es} t := by
    refine ⟨n, fun i => ?_⟩
    rw [(pads t (open_standard t)).size i]
    exact standard_dvd t i
  inventory_card := inventory_card

end OAI.NumberTheory.Transcendence.VolumeComparison.SortedPadding
