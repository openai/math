module

public import OAI.NumberTheory.Langlands.Search.Tile.Stamp
public import Mathlib.Data.Prod.Lex

/-!
# A program for ordering dots

We have several blocks, each with a given dot footprint and a subset to be
tested first, both column-closed. The precedence rule is:

* by block,
* by band: tested; remaining-initial; remaining-central; remaining-outer,
* then by age, breaking ties on dot code.

The order depends on the scan bin only after initial dots (in each block).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Search.Tile

variable {g n : ℕ} {a : Ax g}

open scoped Classical

/-- Tiered priority: 0 initial, 1 central, 2 outer. -/
def tier (b : Bin n) (u : Square g n a) : ℕ :=
  if Initial u.2 then 0 else if u.1 ∈ core a b then 1 else 2

lemma tier_zero (b : Bin n) (u : Square g n a) :
    tier b u = 0 ↔ Initial u.2 := by
  unfold tier
  split_ifs <;> simp_all

lemma tier_one (b : Bin n) (u : Square g n a) :
    tier b u = 1 ↔ Central b u := by
  unfold tier Central
  split_ifs <;> simp_all

lemma tier_mono (b : Bin n) (x : Col g n a) {y z} (h : y ≤ z) :
    tier b (x, y) ≤ tier b (x, z) := by
  change y.val ≤ z.val at h
  change (if Initial y then _ else _) ≤ if Initial z then _ else _
  split_ifs with hy hz <;> try decide
  all_goals unfold Initial at *; omega

def serial (b : Bin n) (q : Dot g n a) : ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (tier b q.2, toLex (q.2.2.val, Encodable.encode q))

variable {q v : Dot g n a} {b b' : Bin n}

lemma serial_injective (b : Bin n) :
    Function.Injective (serial (g := g) (a := a) b) := by
  intro q v h
  apply Encodable.encode_injective
  exact congrArg (fun x => (ofLex (ofLex x).2).2) h

lemma serial_mono (b : Bin n) (ℓ : Lab g n a) (x) {y z} (h : y < z) :
    serial b (ℓ, x, y) < serial b (ℓ, x, z) := by
  refine Prod.Lex.toLex_lt_toLex.mpr ?_
  rcases (tier_mono b x h.le).lt_or_eq with h'|h'
  · exact Or.inl h'
  exact Or.inr ⟨h', Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)⟩

lemma serial_lt (hq : Initial q.2.2) (hv : Central b v.2) :
    serial b q < serial b v := by
  apply Prod.Lex.toLex_lt_toLex.mpr
  left
  simp [(tier_zero _ _).mpr hq, (tier_one _ _).mpr hv]

lemma serial_initial (hq : Initial q.2.2) :
    serial b v < serial b q ↔ serial b' v < serial b' q := by
  simp only [serial, Prod.Lex.toLex_lt_toLex, (tier_zero _ _).mpr hq,
    tier_zero, Nat.not_lt_zero, false_or]

lemma serial_le_cases (h : serial b q ≤ serial b v) (hv : Central b v.2) :
    Initial q.2.2 ∨ (Central b q.2 ∧ q.2.2 ≤ v.2.2) := by
  simp only [serial, Prod.Lex.toLex_le_toLex, (tier_one _ _).mpr hv] at h
  rcases h with h|⟨h,h'⟩
  · exact Or.inl ((tier_zero _ _).mp (Nat.lt_one_iff.mp h))
  · exact Or.inr ⟨(tier_one _ _).mp h,
      h'.elim (fun lt => Fin.le_def.mpr lt.le) (fun he => Fin.le_def.mpr he.1.le)⟩

namespace Program

def key (b : Bin n) (T : Set (Dot g n a)) (q : Dot g n a) :
    ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (if q ∈ T then 0 else 1, serial b q)

variable {T : Set (Dot g n a)}

lemma key_injective (b : Bin n) (T : Set (Dot g n a)) :
    Function.Injective (key b T) := by
  intro q v h
  exact serial_injective b (congrArg (fun x => (ofLex x).2) h)

lemma key_mono (b : Bin n) (ht : Down T) (ℓ x) {y z} (h : y < z) :
    key b T (ℓ, x, y) < key b T (ℓ, x, z) := by
  simp only [key, Prod.Lex.toLex_lt_toLex, serial_mono b ℓ x h, and_true, ← le_iff_lt_or_eq]
  split_ifs <;> try decide
  rename_i hn hz
  exact (hn (ht h.le hz)).elim

lemma key_test (hq : q ∈ T) :
    key b T v < key b T q ↔ v ∈ T ∧ serial b v < serial b q := by
  simp [key, Prod.Lex.toLex_lt_toLex, hq]

lemma key_initial (hq : Initial q.2.2) :
    key b T v < key b T q ↔ key b' T v < key b' T q := by
  simp only [key, Prod.Lex.toLex_lt_toLex, serial_initial (b := b) (b' := b') hq]

lemma key_central (ht : ∀ v ∈ T, Initial v.2.2) (hq : Central b q.2) :
    key b T v < key b T q ↔ serial b v < serial b q := by
  have hn : q ∉ T := fun h => hq.1 (ht q h)
  by_cases hv : v ∈ T
  · simpa [key, Prod.Lex.toLex_lt_toLex, hv, hn] using serial_lt (ht v hv) hq
  simp [key, Prod.Lex.toLex_lt_toLex, hv, hn]

end Program

structure Program (g n k : ℕ) (a : Ax g) where
  total : Fin (k + 1) → Set (Dot g n a)
  test : Fin (k + 1) → Set (Dot g n a)

namespace Program

variable {k : ℕ} (p : Program g n k a)

structure OK : Prop where
  total (i) : Down (p.total i)
  test (i) : Down (p.test i)
  sub (i) : p.test i ⊆ p.total i
  uniq {i j q} : q ∈ p.total i → q ∈ p.total j → i = j

def all := ⋃ i, p.total i

def prior (b) (i) (q) :=
  (⋃ j < i, p.total j) ∪ {v | v ∈ p.total i ∧ key b (p.test i) v < key b (p.test i) q}

def before (b) (q) := ⋃ i, ⋃ _ : q ∈ p.total i, p.prior b i q

variable {i j : Fin (k + 1)}

lemma mem_prior :
    v ∈ p.prior b i q ↔
      (∃ j < i, v ∈ p.total j) ∨
        v ∈ p.total i ∧ key b (p.test i) v < key b (p.test i) q := by
  simp only [prior, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]

lemma subset_all : p.before b q ⊆ p.all := by
  apply Set.iUnion₂_subset
  intro i _ t ht
  rcases p.mem_prior.mp ht with ⟨j, _, h⟩ | ⟨h, _⟩
  · exact Set.mem_iUnion.mpr ⟨_, h⟩
  · exact Set.mem_iUnion.mpr ⟨_, h⟩

lemma prior_lt (hq : q ∈ p.total i)
    (h : i < j ∨ i = j ∧ key b (p.test i) q < key b (p.test i) v) :
    insert q (p.prior b i q) ⊆ p.prior b j v := by
  rcases h with h | ⟨rfl, h⟩
  · refine Set.insert_subset (p.mem_prior.mpr (Or.inl ⟨_, h, hq⟩)) fun t ht => ?_
    refine p.mem_prior.mpr (Or.inl ?_)
    rcases p.mem_prior.mp ht with ⟨j', hj', h'⟩ | ⟨h', _⟩
    · exact ⟨_, hj'.trans h, h'⟩
    exact ⟨_, h, h'⟩
  · refine Set.insert_subset (p.mem_prior.mpr (Or.inr ⟨hq, h⟩)) fun t ht =>
      p.mem_prior.mpr ((p.mem_prior.mp ht).imp_right (fun he => ⟨he.1, he.2.trans h⟩))

namespace OK

variable {p} (h : p.OK)
include h

lemma all : Down p.all := down_iUnion h.total

lemma eq (hq : q ∈ p.total i) : p.before b q = p.prior b i q := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun j hj => ?_)
    (fun _ he => Set.mem_iUnion₂.mpr ⟨i,hq,he⟩)
  rw [h.uniq hj hq]

lemma prior : Down (p.prior b i q) := by
  refine Down.union (down_iUnion fun j => down_iUnion fun _ => h.total j) ?_
  rintro ℓ x y z hy ⟨ht, hk⟩
  rcases hy.eq_or_lt with rfl | hlt
  · exact ⟨ht, hk⟩
  exact ⟨h.total i hy ht, (key_mono b (h.test i) ℓ x hlt).trans hk⟩

lemma ready (b) (hq : q ∈ p.all) : Ready (p.before b q) q := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
  rw [h.eq hi]
  refine ⟨h.prior, ?_, fun {y} hy => ?_⟩
  · intro he
    rcases p.mem_prior.mp he with ⟨j, hj, he⟩ | ⟨_, he⟩
    · exact hj.ne (h.uniq he hi)
    exact lt_irrefl _ he
  · exact p.mem_prior.mpr (Or.inr ⟨h.total i hy.le hi, key_mono b (h.test i) _ _ hy⟩)

lemma ordered (b) (hq : q ∈ p.all) (hv : v ∈ p.all) (hne : q ≠ v) :
    insert q (p.before b q) ⊆ p.before b v ∨ insert v (p.before b v) ⊆ p.before b q := by

  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
  rw [h.eq hi, h.eq hj]
  rcases lt_trichotomy i j with hl|rfl|hl
  · exact Or.inl (p.prior_lt hi (Or.inl hl))
  · exact ((key_injective b (p.test i)).ne hne).lt_or_gt.imp
      (fun he => p.prior_lt hi (Or.inr ⟨rfl, he⟩))
      (fun he => p.prior_lt hj (Or.inr ⟨rfl, he⟩))
  exact Or.inr (p.prior_lt hj (Or.inl hl))

lemma test_eq (hq : q ∈ p.test i) : p.before b q =
    (⋃ j < i, p.total j) ∪ {v | v ∈ p.test i ∧ serial b v < serial b q} := by
  rw [h.eq (h.sub i hq), Program.prior]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, key_test hq]
  exact and_iff_right_of_imp (fun he => h.sub i he.1)

lemma test_congr {p' : Program g n k a} (h' : p'.OK)
    (hq : q ∈ p.test i) (hi : Initial q.2.2)
    (ht : p.test i = p'.test i)
    (he : ∀ j < i, p.total j = p'.total j) :
    p.before b q = p'.before b' q := by
  rw [h.test_eq hq, h'.test_eq (ht ▸ hq)]
  congr 1
  · exact Set.iUnion₂_congr he
  · ext v
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ht, serial_initial (b' := b') hi]

end OK

lemma initial (hi : Initial q.2.2) : p.before b q = p.before b' q := by
  simp only [before, prior, key_initial (b := b) (b' := b') hi]

end Program
end OAI.NumberTheory.Langlands.Search.Tile
