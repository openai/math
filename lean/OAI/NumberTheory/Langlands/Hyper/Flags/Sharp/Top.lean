module

public import OAI.NumberTheory.Langlands.Hyper.Flags.Sharp.Power
public import OAI.NumberTheory.Langlands.Hyper.Flags.Horizontal
import OAI.NumberTheory.Langlands.Hyper.Flags.Relative

/-!
# Sharpness: surjectivity can fail in degree 2N-1

col:sharp. Product of all generators, placed on a relative top cocycle.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper.Flags

namespace Sharp

variable (k : Type) [Field k]

def trivialRule {R : Type*} [Ring R] [Algebra k R]
    (b : DGA k R) : Attach b (line k) where
  d := 0
  degree := Grade.degree_zero
  closed _ := map_zero _

abbrev scal := (ground k).dga
abbrev E := W (scal k) (line k)
abbrev plain (_ : ℕ) := trivialRule k (scal k)

variable [CharZero k]

lemma plain_d (x) : d (plain k) x = 0 := by
  induction x using induction (scal k) (line k) with
  | base => exact (d_ι ..).trans (map_zero _)
  | gen => exact (d_u ..).trans (map_zero _)
  | add _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul _ _ hx hy => rw [d_mul, hx, hy, zero_mul, mul_zero, add_zero]

lemma plain_D (f) : D (plain k) f = δ f := funext fun _ => by
  rw [D, plain_d, smul_zero, add_zero]

def word : ℕ → E k
  | 0 => 1
  | n+1 => u (scal k) (line k) n 1 * word n

lemma word_value (n) : Value (Finset.range n) n (word k n) := by
  induction n with
  | zero =>
    rw [word, Nat.cast_zero]
    exact ⟨.one, (sign _ _).homog_one⟩
  | succ n ih =>
    rw [word, Finset.range_add_one, Nat.cast_succ, add_comm _ 1]
    exact (Value.gen Grade.homog_pure (Finset.mem_insert_self ..)).mul
      (ih.mono (Finset.subset_insert ..))

lemma word_all (n) : All (Finset.range n) (word k n) := by
  induction n with
  | zero =>
    intro i hi
    simp at hi
  | succ n ih =>
    rw [word, Finset.range_add_one]
    intro i hi
    rw [map_mul]
    rcases Finset.mem_insert.mp hi with rfl|hi
    · rw [del_u, ite_eq_left rfl, zero_mul]
    · rw [ih i hi, mul_zero]

-- Nonvanishing by differentiation.
def includeWord : (sign (scal k) (line k)).Hom (sign (poly k) (line k)) :=
  lift _ _ ((ι _ _).comp (Poly.C (ground k) k)) (u _ _) (degree_u _ _)

lemma include_succ (n) :
    includeWord k (word k (n+1)) =
      u (poly k) (line k) n 1 * includeWord k (word k n) := by
  rw [word, map_mul, includeWord, lift_u]

def partialRule (i j : ℕ) :=
  if i = j then attach k else trivialRule k (poly k)

lemma partial_zero (n i) (le : n ≤ i) :
    d (partialRule k i) (includeWord k (word k n)) = 0 := by
  induction n with
  | zero =>
    rw [word, map_one]
    exact (algebra _).d_one
  | succ n ih =>
    have e : (partialRule k i n).d 1 = 0 := by
      rw [partialRule, ite_eq_right (by omega)]
      rfl
    rw [include_succ, d_mul, ih (by omega), mul_zero, add_zero, d_u, e, map_zero, zero_mul]

lemma d_const_pow_mul (r : ℕ → Attach (poly k) (line k)) (m : ℕ) (x) :
    d r (const k ^ m * x) = const k ^ m * d r x := by
  induction m with
  | zero => simp
  | succ _ ih => rw [pow_succ', mul_assoc, d_times, ih, mul_assoc]

lemma include_ne (n m : ℕ) :
    const k ^ m * includeWord k (word k n) ≠ 0 := by
  induction n generalizing m with
  | zero =>
    rw [word, map_one, mul_one, const, ← map_pow]
    exact fun e => X_ne k m (ι_inj (poly k) (line k) (e.trans (map_zero _).symm))
  | succ n ih =>
    intro e
    have h := congrArg (d (partialRule k n)) e
    have en : (partialRule k n n).d 1 = X k := by rw [partialRule, ite_eq_left rfl]; rfl
    rw [d_const_pow_mul, include_succ, d_mul, partial_zero _ _ _ le_rfl,
      mul_zero, add_zero, d_u, en, map_zero] at h
    apply ih (m+1)
    rw [pow_succ, mul_assoc]
    exact h

lemma word_ne (n) : word k n ≠ 0 := by
  intro e
  exact include_ne k n 0 (by rw [e, map_zero, mul_zero])

lemma top (J : Face) (hj : 0 < J.card)
    (x : E k) (hx : Value J J.card x) (ne : x ≠ 0) (all : All J x) :
    ∃ f, Plain J (2*J.card-1) f ∧ Closed (plain k) J f ∧
      (∀ s, On J s → f s ∈ Submodule.span k {x} ∧ (len s ≠ J.card → f s = 0)) ∧
      ¬ FromBase (plain k) J (2*J.card-1) f := by
  let M := Submodule.span k {x}
  have mem : x ∈ M := Submodule.subset_span rfl
  obtain ⟨y, hy, ess⟩ := Relative.top_class (M := M.toAddSubgroup) mem ne J
  let f := fun s => if len s = J.card then y s else 0
  have fe : f [] = 0 := ite_eq_right (by rw [len_nil]; omega)
  refine ⟨f, ⟨fun s hs => ?_, fe⟩,
    fun s hs => ?_, fun s hs => ⟨?_, fun l => ite_eq_right l⟩, ?_⟩
  · by_cases e : len s = J.card
    · rw [show f s = y s from ite_eq_left e,
        show 2*(J.card:ℤ)-1+1-len s = J.card by omega]
      by_cases sub : J ⊆ carrier s
      · have : M ≤ Value.space _ _ (carrier s) J.card :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hx.mono sub))
        exact this (hy.mem s hs e)
      rw [hy.van s hs e sub]
      exact .zero
    rw [show f s = 0 from ite_eq_right e]
    exact .zero
  · rw [plain_D]
    exact δ_vanish fun _ _ _ => ite_eq_right (by have := On.length hs; omega)
  · dsimp only [f]
    split
    · next e => exact hy.mem s hs e
    · exact M.zero_mem
  · intro h
    obtain ⟨v, hv, eq⟩ := (fromBase_iff fe).mp h
    rw [plain_D] at eq
    obtain ⟨P, fix, van⟩ := extractor (scal k) (line k) J
    refine ess ⟨fun s => P (v s),
      ⟨fun _ _ _ => trivial, fun s hs _ => van _ _ (hv s hs).here⟩,
      fun s hs l => ?_⟩
    rw [δ_map, eq s hs, show f s = y s from ite_eq_left l]
    obtain ⟨z, ez⟩ := Submodule.mem_span_singleton.mp (hy.mem s hs l)
    rw [← ez, map_smul, fix x all]

/-- The product contributes in top length, outside the image. -/
theorem contribution (n : ℕ) (hn : 0 < n) :
    ∃ f, Plain (Finset.range n) (2*n-1) f ∧ Closed (plain k) (Finset.range n) f ∧
      (∀ s, On (Finset.range n) s →
        f s ∈ Submodule.span k {word k n} ∧ (len s ≠ n → f s = 0)) ∧
      ¬ FromBase (plain k) (Finset.range n) (2*n-1) f := by
  have h := top k (Finset.range n)
  rw [Finset.card_range] at h
  exact h hn _ (word_value k n) (word_ne k n) (word_all k n)

theorem not_epi (n : ℕ) (hn : 0 < n) :
    ¬ Epi (plain k) (Finset.range n) (2*n-1) := by
  intro h
  obtain ⟨f, hf, z, _, ne⟩ := contribution k n hn
  exact ne (h f hf z)

end Sharp
end OAI.NumberTheory.Langlands.Hyper.Flags
