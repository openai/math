module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt.Roots
import OAI.NumberTheory.Langlands.PadicIndices
import OAI.NumberTheory.Langlands.TeichmullerRepresentatives

/-!
# Uniformizer expansions

Elementary compact argument so that residue constant comparison in Tilt,
coefficient depths and inertia all come together.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Transport

open ArithmeticGeometry.Langlands

open LExt

abbrev F (p : ℕ) [Fact p.Prime] := Tilt p (Cp p)

variable {p : ℕ} [Fact p.Prime] (K : LExt p)

abbrev e := ramIndex ℚ_[p] K
abbrev q := resCard K

lemma p_depth : Depth p (p : K) 1 := by
  rw [Depth, ← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap'',
    Padic.norm_p, pRad, Real.rpow_neg (Nat.cast_nonneg p), Real.rpow_one]

/-- Good scalar coefficients for exact expansions. -/
structure Good (x : K) : Prop where
  integral : Deep p x 0
  fix : ∀ i ∈ K.tail 0, i x = x
  integer : x ≠ 0 → ∃ n : ℤ, Depth p x n
  lifts : ∃ u : F p, u ^ q K = u ∧ Deep p (u.sharp - K.inc x) 1

lemma good_zero : Good K 0 where
  integral := deep_zero
  fix i _ := map_zero i
  integer h := (h rfl).elim
  lifts := ⟨0, zero_pow (Nat.ne_zero_of_lt (one_lt_resCard K)), by simp⟩

lemma good_closed : IsClosed {x | Good K x} := by
  apply isClosed_of_closure_subset
  intro x hx
  have approx (d : ℝ) : ∃ y, Good K y ∧ Deep p (x - y) d := by
    obtain ⟨y, hy, e⟩ := Metric.mem_closure_iff.mp hx _ (pRad_pos p d)
    exact ⟨y, hy, by simpa [Deep, dist_eq_norm] using e.le⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨y, h, e⟩ := approx 0
    simpa using e.add h.integral
  · intro i hi
    rw [← sub_eq_zero]
    apply eq_zero_of_forall_deep (p:=p)
    intro d
    obtain ⟨y, h, e⟩ := approx d
    have m : Deep p (i x - y) d := by
      rw [← h.fix i hi, ← map_sub, Deep, K.norm_act]
      exact e
    exact m.trans e.symm
  · intro hn
    obtain ⟨d, hd⟩ := exists_depth p hn
    obtain ⟨y, h, e⟩ := approx (d + 1)
    have k := hd.of_sub e.symm (lt_add_one d)
    obtain ⟨n, a⟩ := h.integer k.ne_zero
    exact ⟨n, k.unique a ▸ hd⟩
  · obtain ⟨y, h, e⟩ := approx 1
    obtain ⟨u, r, s⟩ := h.lifts
    refine ⟨u, r, s.trans ?_⟩
    rw [← map_sub, Deep, K.norm_inc]
    exact e.symm

lemma good_compact : IsCompact {x | Good K x} :=
  (integers.isCompact K).of_isClosed_subset (good_closed K)
    (fun _ hx ↦ deep_zero_iff.mp (Good.integral hx))

/-- Residue representatives. -/
structure Digit (x : K) : Prop where
  integral : Deep p x 0
  power : x ^ q K = x

lemma zero_digit : Digit K 0 :=
  ⟨deep_zero, zero_pow (Nat.ne_zero_of_lt (one_lt_resCard K))⟩

namespace Digit

variable {K} {x y : K}

lemma ext (dx : Digit K x) (dy : Digit K y) (h : ‖x - y‖ < 1) : x = y := by
  let X : integers K := ⟨x, deep_zero_iff.mp dx.integral⟩
  let Y : integers K := ⟨y, deep_zero_iff.mp dy.integral⟩
  suffices X = Y from congrArg Subtype.val this
  by_contra hn
  have lt := integers.pow_closer (cast_resCard K)
    (integers.residue_eq.mpr (by rw [dist_eq_norm]; exact h)) hn
  rw [show X ^ resCard K = X from Subtype.ext dx.power,
    show Y ^ resCard K = Y from Subtype.ext dy.power] at lt
  exact lt_irrefl _ lt

lemma unit (dx : Digit K x) (hx : x ≠ 0) : Depth p x 0 :=
  depth_zero_iff.mpr (le_antisymm (deep_zero_iff.mp dx.integral)
    (not_lt.mp fun h ↦ hx (dx.ext (zero_digit K) (by rwa [sub_zero]))))

lemma fixed (dx : Digit K x) (i : K.G) (hi : i ∈ K.tail 0) : i x = x := by
  have di : Digit K (i x) :=
    ⟨by rw [Deep, K.norm_act]; exact dx.integral, by rw [← map_pow, dx.power]⟩
  apply di.ext dx
  replace hi : i ∈ Ram.inertia ℚ_[p] K :=
    Ram.upper_le_inertia ℚ_[p] K _ (K.tail_le_left 0 hi)
  exact (Ram.mem_inertia_iff ℚ_[p] K i).mp hi ⟨x, deep_zero_iff.mp dx.integral⟩

lemma lift (dx : Digit K x) : ∃ u : F p, u ^ q K = u ∧ u.sharp = K.inc x := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (resDegree_pos ℚ_[p] K).ne'
  let r := p ^ m
  have hr : r * p = q K := by
    rw [q, resCard_eq_pow ℚ_[p] K, resCard_padic, hm, pow_succ]
  let a (n : ℕ) := K.inc (x ^ r ^ n)
  have h (n : ℕ) : a (n + 1) ^ p = a n := by
    unfold a
    rw [← map_pow, ← pow_mul, pow_succ, mul_assoc, hr, mul_comm (r ^ n),
      pow_mul, dx.power]
  refine ⟨⟨a, h⟩, ?_, ?_⟩
  · ext n
    rw [Tilt.val_pow]
    change a n ^ q K = a n
    unfold a
    rw [← map_pow, ← pow_mul, mul_comm, pow_mul, dx.power]
  · change K.inc (x ^ r ^ 0) = _
    rw [pow_zero, pow_one]

lemma blend (dx : Digit K x) (dy : Good K y) : Good K (x + p * y) := by
  have h := (p_depth K).deep.mul_of_zero dy.integral
  refine ⟨dx.integral.add (h.mono zero_le_one), fun i hi ↦ ?_, fun hn ↦ ?_, ?_⟩
  · rw [map_add, map_mul, map_natCast, dx.fixed i hi, dy.fix i hi]
  · by_cases hx : x = 0
    · rw [hx, zero_add] at hn ⊢
      obtain ⟨n, b⟩ := dy.integer (right_ne_zero_of_mul hn)
      exact ⟨1 + n, by push_cast; exact (p_depth K).mul b⟩
    exact ⟨0, by rw [Int.cast_zero]; exact (dx.unit hx).add h zero_lt_one⟩
  · obtain ⟨u, r, s⟩ := dx.lift
    refine ⟨u, r, ?_⟩
    rw [s]
    apply Deep.symm
    rw [← map_sub, add_sub_cancel_left, Deep, K.norm_inc]
    exact h

end Digit

variable {K} {π : K}

lemma residue_match (L : Type) [NontriviallyNormedField L] [LocalFld L]
    [IsUltrametricDist L] {a : L} (ha : ‖a‖ ≤ 1) :
    ∃ x : L, ‖x‖ ≤ 1 ∧ x ^ resCard L = x ∧ dist a x < 1 := by
  let A : integers L := ⟨a, ha⟩
  let X := teich L (IsLocalRing.residue _ A)
  have r : X ^ resCard L = X := by unfold X; rw [← map_pow, pow_resCard]
  exact ⟨X, X.prop, congrArg Subtype.val r,
    (integers.residue_eq (x:=A) (y:=X)).mp (residue_teich _).symm⟩

lemma residue_step (hπ : IsUnif π) {a : K} (ha : Deep p a 0) :
    ∃ x, Digit K x ∧ ∃ b : K, Deep p b 0 ∧ a = x + b * π := by
  obtain ⟨X, n, r, d⟩ := residue_match K (deep_zero_iff.mp ha)
  refine ⟨X, ⟨deep_zero_iff.mpr n, r⟩, (a - X) / π, ?_,
    by rw [div_mul_cancel₀ _ hπ.ne_zero, add_sub_cancel]⟩
  rw [deep_zero_iff, norm_div, div_le_one (norm_pos_iff.mpr hπ.ne_zero),
    ← Ram.depth_le_depth ℚ_[p], depth_iff.mp (K.depth_unif hπ),
    ht, Ram.height_one, Ram.inv_ramIndex_le_depth]
  exact (dist_eq_norm a X) ▸ d

def series {n : ℕ} (π : K) (x : Fin n → K) := ∑ i, x i * π ^ i.val

lemma digits_step (hπ : IsUnif π) {a : K} (ha : Deep p a 0) (n : ℕ) :
    ∃ x : Fin n → K, (∀ i, Digit K (x i)) ∧
      Deep p (a - series π x) (n * K.ht 1) := by
  induction n generalizing a with
  | zero =>
    exact ⟨![], fun i => Fin.elim0 i, by simpa [series]⟩
  | succ n ih =>
    obtain ⟨x, hx, b, hb, rfl⟩ := residue_step hπ ha
    obtain ⟨y, hy, h⟩ := ih hb
    refine ⟨Fin.cons x y, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa
      · simpa
    · rw [series, Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, pow_zero, mul_one,
        add_sub_add_left_eq_sub, Nat.cast_succ, add_mul, one_mul]
      simp only [Fin.cons_succ, Fin.val_succ, pow_succ, ← mul_assoc, ← Finset.sum_mul,
        ← sub_mul]
      exact h.mul (K.depth_unif hπ).deep

lemma approx (hπ : IsUnif π) {a : K} (ha : Deep p a 0) (n : ℕ) :
    ∃ x : Fin (e K) → K, (∀ i, Good K (x i)) ∧ Deep p (a - series π x) n := by
  induction n generalizing a with
  | zero =>
    exact ⟨fun _ ↦ 0, fun _ ↦ good_zero K, by simpa [series]⟩
  | succ n ih =>
    obtain ⟨x, dx, b⟩ := digits_step hπ ha (e K)
    have he : (e K : ℝ) ≠ 0 := by exact_mod_cast (ramIndex_pos ℚ_[p] K).ne'
    rw [ht, Ram.height_one, mul_one_div_cancel he] at b
    let y := (a - series π x) / p
    have hy : Deep p y 0 := by
      simpa using b.div (p_depth K).shallow
    obtain ⟨z, g, h⟩ := ih hy
    refine ⟨fun i ↦ x i + p * z i, fun i ↦ (dx i).blend (g i), ?_⟩
    have hs : series π (fun i ↦ x i + p * z i) = series π x + p * series π z := by
      simp [series, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
    have r : (p:K) * y = a - series π x :=
      mul_div_cancel₀ _ (p_depth K).ne_zero
    rw [hs, ← sub_sub, ← r, ← mul_sub, Nat.cast_succ, add_comm (n:ℝ)]
    exact (p_depth K).deep.mul h

lemma expand (hπ : IsUnif π) {a : K} (ha : Deep p a 0) :
    ∃ x : Fin (e K) → K, (∀ i, Good K (x i)) ∧ series π x = a := by
  have c : IsCompact {x : Fin (e K) → K | ∀ i, Good K (x i)} :=
    isCompact_pi_infinite (fun _ ↦ good_compact K)
  apply (c.image (show Continuous (series π) from by unfold series; fun_prop)).isClosed.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨d, rfl⟩ := exists_pRad_eq p hε
  obtain ⟨n, hn⟩ := exists_nat_gt d
  obtain ⟨x, hx, h⟩ := approx hπ ha n
  exact ⟨_, ⟨x, hx, rfl⟩, by rw [dist_eq_norm]; exact h.norm_le.trans_lt (pRad_strictAnti p hn)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Transport
