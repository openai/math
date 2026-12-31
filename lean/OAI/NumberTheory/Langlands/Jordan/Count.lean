module

public import OAI.NumberTheory.Langlands.Jordan.Nullity

/-!
# Primitive quotients for an operator
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Jordan

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

open Module Function

variable (N : End k V)

abbrev K (m : ℕ) := LinearMap.ker (N ^ m)

abbrev π := (LinearMap.range N).mkQ

/-- Filtration on the cokernel by string length. -/
def C (m : ℕ) := (K N m).map (π N)

/-- Subspace to quotient out. -/
def rel (m : ℕ) := (C N m).comap (C N (m + 1)).subtype

/-- Primitive quotient: heads of strings of length m+1. -/
abbrev Head (m : ℕ) := C N (m + 1) ⧸ rel N m

def projHead (m : ℕ) : K N (m + 1) →ₗ[k] Head N m :=
  (rel N m).mkQ ∘ₗ (π N).restrict (fun x hx => ⟨x, hx, rfl⟩)

theorem projHead_surjective (m : ℕ) : Surjective (projHead N m) := by
  intro v
  obtain ⟨⟨_, x, hx, rfl⟩, rfl⟩ := (rel N m).mkQ_surjective v
  exact ⟨⟨x, hx⟩, rfl⟩

theorem K_step (m : ℕ) (x : V) :
    N x ∈ K N m ↔ x ∈ K N (m + 1) := by
  unfold K
  rw [pow_succ, LinearMap.mem_ker, LinearMap.mem_ker, End.mul_apply]

theorem K_mono : Monotone (K N) := by
  apply monotone_nat_of_le_succ
  intro m x hx
  rw [K, LinearMap.mem_ker, pow_succ', End.mul_apply, LinearMap.mem_ker.mp hx, map_zero]

theorem K_zero : K N 0 = ⊥ := by
  rw [K, pow_zero]
  exact LinearMap.ker_id

theorem C_mono : Monotone (C N) :=
  fun _ _ h => Submodule.map_mono (K_mono N h)

theorem ker_le_K (m : ℕ) : LinearMap.ker N ≤ K N (m + 1) := by
  simpa [K] using K_mono N (show 1 ≤ m + 1 by omega)

theorem projHead_eq_zero (m : ℕ) (x : K N (m + 1)) :
    projHead N m x = 0 ↔ ∃ y ∈ K N (m + 2), x.val - N y ∈ K N m := by
  rw [projHead, LinearMap.comp_apply, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  change π N x.val ∈ C N m ↔ _
  constructor
  · rintro ⟨z, hz, he⟩
    have hx : x.val - z ∈ LinearMap.range N := by
      rw [← (LinearMap.range N).ker_mkQ]
      change π N (x.val - z) = 0
      rw [map_sub, he, sub_self]
    obtain ⟨y, hy⟩ := hx
    refine ⟨y, (K_step N (m+1) y).mp ?_, ?_⟩
    · rw [hy]
      exact Submodule.sub_mem _ x.property (K_mono N m.le_succ hz)
    · rwa [hy, sub_sub_cancel]
  · rintro ⟨y, _, hy⟩
    have he : π N (N y) = 0 := by
      rw [← LinearMap.mem_ker, π, Submodule.ker_mkQ]
      exact ⟨_, rfl⟩
    exact ⟨_, hy, by rw [map_sub, he, sub_zero]⟩

/-- A stable subspace spanning the primitive quotients contains the full
nilpotent-primary component. -/
theorem span_heads {b : ℕ} (hb : K N (b + 1) ≤ K N b)
    (S : Submodule k V) (hS : ∀ x ∈ S, N x ∈ S)
    (h : ∀ m < b, ∀ v, ∃ x : K N (m + 1), x.val ∈ S ∧ projHead N m x = v) :
    K N b ≤ S := by
  have step (m : ℕ) (hm : m ≤ b) : K N (m + 1) ≤ S ⊔ K N m := by
    induction hm using Nat.decreasingInduction with
    | self => exact hb.trans le_sup_right
    | of_succ m hm ih =>
      intro x hx
      obtain ⟨z, hz, he⟩ := h m hm (projHead N m ⟨x, hx⟩)
      obtain ⟨y, hy, hy'⟩ := (projHead_eq_zero N m (⟨x, hx⟩ - z)).mp (by
        rw [map_sub, he, sub_self])
      change x - z.val - N y ∈ K N m at hy'
      obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp (ih hy)
      rw [map_add] at hy'
      exact Submodule.mem_sup.mpr
        ⟨_, S.add_mem hz (hS s hs), _, (K N m).add_mem hy' ((K_step N m t).mpr ht), by abel⟩
  suffices ∀ m ≤ b, K N m ≤ S from this b le_rfl
  intro m hm
  induction m with
  | zero => rw [K_zero]; exact bot_le
  | succ m ih => exact (step m (by omega)).trans (sup_le le_rfl (ih (by omega)))

end OAI.NumberTheory.Langlands.Jordan

/-!
## Counts via primitive quotient dimensions
-/

namespace OAI.NumberTheory.Langlands.Jordan

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

open Module Function

theorem finrank_map {W : Type*} [AddCommGroup W] [Module k W]
    (S : Submodule k V) (f : V →ₗ[k] W) :
    finrank k (S.map f) + finrank k ↥(S ⊓ LinearMap.ker f) = finrank k S := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← (Submodule.comapSubtypeEquivOfLe (p := S ⊓ LinearMap.ker f)
    inf_le_left).finrank_eq]
  have he : (S ⊓ LinearMap.ker f).comap S.subtype = (LinearMap.ker f).comap S.subtype := by
    ext x
    exact and_iff_right x.property
  rwa [he]

variable (N : End k V)

theorem dim_C (m : ℕ) :
    finrank k (C N m) + finrank k (K N (m + 1)) =
      finrank k (K N m) + finrank k (LinearMap.ker N) := by
  have he : (K N m ⊓ LinearMap.ker (π N)) = (K N (m + 1)).map N := by
    rw [π, Submodule.ker_mkQ]
    ext
    constructor
    · rintro ⟨hx, x, rfl⟩
      exact ⟨_, (K_step N m x).mp hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(K_step N m x).mpr hx, x, rfl⟩
  have h := finrank_map (K N m) (π N)
  have h' := finrank_map (K N (m + 1)) N
  rw [he] at h
  rw [inf_eq_right.mpr (ker_le_K N m)] at h'
  rw [C, ← h', ← add_assoc, h]

theorem dim_head_add (m : ℕ) :
    finrank k (Head N m) + finrank k (C N m) = finrank k (C N (m + 1)) := by
  have he : finrank k (rel N m) = finrank k (C N m) :=
    (Submodule.comapSubtypeEquivOfLe (C_mono N m.le_succ)).finrank_eq
  rw [← he]
  exact (rel N m).finrank_quotient_add_finrank

theorem dim_head (m : ℕ) :
    finrank k (Head N m) + finrank k (K N m) + finrank k (K N (m + 2)) =
      2 * finrank k (K N (m + 1)) := by
  have := dim_head_add N m
  have := dim_C N m
  have h := dim_C N (m + 1)
  rw [show m + 1 + 1 = m + 2 by rfl] at h
  omega

variable (A : End k V) (x : k)

theorem count_eq (m : ℕ) :
    count A x m = finrank k (Head (A - x • 1) m) := by
  simp only [count, nullity_eq]
  have h := dim_head (A - x • 1) m
  unfold K at h
  omega

theorem count_add (m : ℕ) :
    count A x m + nullity A x m + nullity A x (m + 2) = 2 * nullity A x (m + 1) := by
  simp only [count_eq, nullity_eq]
  exact dim_head ..

theorem count_of_stable {m : ℕ} (h : nullity A x (m + 1) ≤ nullity A x m) :
    count A x m = 0 := by
  have := count_add A x m
  have := nullity_mono A x (show m + 1 ≤ m + 2 from Nat.le_succ _)
  omega

theorem count_of_ge {m : ℕ} (hm : finrank k V ≤ m) : count A x m = 0 := by
  classical
  apply count_of_stable
  rw [nullity_eq_count_roots A x hm]
  exact nullity_le_count_roots ..

theorem count_of_notMem (hx : x ∉ A.charpoly.roots) (m : ℕ) : count A x m = 0 := by
  simp only [count, nullity_of_notMem A x hx]

theorem count_of_semisimpleAt (hx : SemisimpleAt A x) {m : ℕ} (hm : 0 < m) :
    count A x m = 0 := by
  classical
  apply count_of_stable
  rw [hx.nullity_eq_count_roots hm]
  exact nullity_le_count_roots ..

/-- Nullities from second differences: abstract telescoping. -/
theorem sum_min_aux (f c : ℕ → ℕ) (b : ℕ) (h0 : f 0 = 0)
    (hb : f b = f (b + 1))
    (h : ∀ m, c m + f m + f (m + 2) = 2 * f (m + 1))
    (n : ℕ) (hn : n ≤ b) :
    ∑ m ∈ Finset.range b, min n (m + 1) * c m = f n := by
  have step (j : ℕ) (hj : j ≤ b) :
      f j + ∑ m ∈ Finset.range b, (if j ≤ m then c m else 0) = f (j + 1) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      rw [Finset.sum_eq_zero, add_zero, hb]
      exact fun m hm => ite_eq_right (not_le.mpr (Finset.mem_range.mp hm))
    | of_succ j hj ih =>
      have he (m : ℕ) : (if j ≤ m then c m else 0) =
          (if j = m then c m else 0) + (if j + 1 ≤ m then c m else 0) := by
        split_ifs <;> omega
      simp_rw [he]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hj)]
      change f (j + 1) + ∑ m ∈ Finset.range b, (if j + 1 ≤ m then c m else 0) = f (j + 2) at ih
      have := h j
      omega
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [← step n (by omega), ← ih (by omega), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    split
    · rw [min_eq_left (by omega), min_eq_left (by omega), add_mul, one_mul]
    · rw [min_eq_right (by omega), min_eq_right (by omega), add_zero]

theorem nullity_eq_sum {b : ℕ} (hb : finrank k V ≤ b) (n : ℕ) :
    nullity A x n = ∑ m ∈ Finset.range b, min n (m + 1) * count A x m := by
  classical
  have h := sum_min_aux (nullity A x) (count A x) b (nullity_zero ..) (by
    rw [nullity_eq_count_roots A x hb, nullity_eq_count_roots A x (by omega)]) (count_add A x)
  obtain hn | hn := le_total n b
  · exact (h n hn).symm
  · rw [nullity_eq_count_roots A x (hb.trans hn), ← nullity_eq_count_roots A x hb,
      ← h b le_rfl]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm := Finset.mem_range.mp hm
    rw [min_eq_right hm, min_eq_right (by omega)]

theorem sum_count_mul [DecidableEq k] {b : ℕ} (hb : finrank k V ≤ b) :
    ∑ m : Fin b, (m.val + 1) * count A x m = A.charpoly.roots.count x := by
  rw [← nullity_eq_count_roots A x hb, nullity_eq_sum A x hb, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun m _ => by rw [min_eq_right (by omega)]

theorem sum_dim_head {b : ℕ} (hb : K N (b + 1) ≤ K N b) :
    ∑ m : Fin b, (m.val + 1) * finrank k (Head N m) = finrank k (K N b) := by
  rw [← sum_min_aux (fun m => finrank k (K N m)) (fun m => finrank k (Head N m)) b
      (by simp [K_zero]) (by rw [le_antisymm hb (K_mono N b.le_succ)]) (dim_head N) b le_rfl]
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun m _ => by rw [min_eq_right (by omega)]

variable {l W : Type*} [Field l] [AddCommGroup W] [Module l W] [FiniteDimensional l W]

theorem nullity_eq_iff_count (B : End l W) (y : l) :
    nullity A x = nullity B y ↔ count A x = count B y := by
  constructor
  · intro h; funext; rw [count, count, h]
  · intro h
    funext n
    rw [nullity_eq_sum A x (le_max_left _ (finrank l W)),
      nullity_eq_sum B y (le_max_right (finrank k V) _), h]

end OAI.NumberTheory.Langlands.Jordan
