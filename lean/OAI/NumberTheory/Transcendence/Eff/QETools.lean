module

public import OAI.NumberTheory.Transcendence.Eff.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Effective QE: symbolic descriptions; pseudo-division and refinements

Here we produce descriptions for the predicates

  there is a root of p in (-1, 1) such that S > 0 and W ≥ 0,

where S and W are lists of polynomials. Polynomials are over the reals.
Assume we can do arithmetic and produce descriptions for sign conditions
and Boolean operations. This abstraction lets us forget that in the
application, coefficients will be functions of parameters and descriptions
need to be symbolic. The final theorem `can_feasible` handles strict
and weak constraints without an explicit root condition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.RealQE

open Polynomial

/-- Problem of producing a description of a proposition. -/
structure Descr where
  write : Prop → ETask

def operations [ERep ℝ] (D : Descr) : ETask :=
  ringOps ℝ ∧ₑ
  (INPUT x y : ℝ, D.write (x < y)) ∧ₑ
  (ALL a b, D.write a ⟶ₑ D.write b ⟶ₑ D.write (a ∧ b)) ∧ₑ
  (ALL a, D.write a ⟶ₑ D.write (¬a))

scoped macro "SYMB " d:ident ", " t:term : term =>
  `(ALL [ERep ℝ] ($d:ident : Descr), operations $d ⟶ₑ $t)

theorem via :
    Can (ALL (D : Descr) (p q : Prop),
      D.write p ⟶ₑ ALL _ : (q ↔ p), D.write q) := by
  eff_intro' D p q h
  rw [h]
  eff

/-- To describe q, describe p, justifying q ↔ p. -/
scoped macro &"describe " p:term : tactic =>
  `(tactic| eff_apply via _ ($p) _ eff_arrow _)

@[effect] theorem can_false :
    Can (SYMB D, D.write False) := by
  eff_intro' D
  describe (0 : ℝ) < 0
  · simp
  · eff

@[effect] theorem can_true :
    Can (SYMB D, D.write True) := by
  eff_intro' D
  describe ¬False
  · simp
  · eff

@[effect] theorem can_or :
    Can (SYMB D, ALL a b, D.write a ⟶ₑ D.write b ⟶ₑ D.write (a ∨ b)) := by
  eff_intro' D a b
  describe ¬(¬a ∧ ¬b)
  · rw [← not_or, not_not]
  · eff

@[effect] theorem can_le :
    Can (SYMB D, INPUT x y : ℝ, D.write (x ≤ y)) := by
  eff_intro' D x y
  rw [← not_lt]
  eff

@[effect] theorem can_eq :
    Can (SYMB D, INPUT x y : ℝ, D.write (x = y)) := by
  eff_intro' D x y
  rw [le_antisymm_iff]
  eff

@[effect] theorem can_ne :
    Can (SYMB D, ALL (α : Type*) (x y : α), D.write (x = y) ⟶ₑ D.write (x ≠ y)) := by
  unfold Ne
  eff

@[effect] theorem can_forall_list :
    Can (SYMB D, ALL (α : Type*) [ERep α] (p : α → Prop),
      (INPUT x, D.write (p x)) ⟶ₑ
      INPUT l : List α, D.write (∀ x ∈ l, p x)) := by
  eff_intro' D α p
  eff_list_induction x l ih
  · simp; eff
  · rw [List.forall_mem_cons]; eff

@[effect] theorem can_exists_list :
    Can (SYMB D, ALL (α : Type*) [ERep α] (p : α → Prop),
      (INPUT x, D.write (p x)) ⟶ₑ
      INPUT l : List α, D.write (∃ x ∈ l, p x)) := by
  eff_intro' D α p
  eff_list_induction x l ih
  · simp; eff
  · simp; eff

@[effect] theorem can_poly_zero :
    Can (SYMB D, INPUT p : ℝ[X], D.write (p = 0)) := by
  eff_intro' D p
  eff_obtain n hn := Poly.can_bound ℝ p
  · eff
  describe ∀ i ∈ List.range (n+1), p.coeff i = 0
  · simp only [List.mem_range]
    constructor
    · rintro rfl; simp
    · intro h
      ext i
      rw [coeff_zero]
      by_cases hi : i < n+1
      · exact h i hi
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · eff

@[effect] theorem can_natDegree_le :
    Can (SYMB D, INPUT (p : ℝ[X]) (n : ℕ), D.write (p.natDegree ≤ n)) := by
  eff_intro' D p n
  eff_obtain m hm := Poly.can_bound ℝ p
  · eff
  describe ∀ i ∈ (List.range (m+1)).filter (fun i => n < i), p.coeff i = 0
  · rw [natDegree_le_iff_coeff_eq_zero]
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨fun h i hi => h _ hi.2, fun h i hi => ?_⟩
    by_cases him : i < m+1
    · exact h i ⟨him, hi⟩
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · eff

@[effect] theorem can_natDegree_eq_succ :
    Can (SYMB D, INPUT (p : ℝ[X]) (n : ℕ), D.write (p.natDegree = n+1)) := by
  eff_intro' D p n
  describe p.natDegree ≤ n+1 ∧ ¬ p.natDegree ≤ n
  · omega
  · eff

/-! ## Sign conditions -/

abbrev Constraints := List ℝ[X]

def weak (L : Constraints) (x : ℝ) : Prop := ∀ q ∈ L, 0 ≤ q.eval x
def strict (L : Constraints) (x : ℝ) : Prop := ∀ q ∈ L, 0 < q.eval x
def low (d : ℕ) (L : Constraints) : Prop := ∀ q ∈ L, q.natDegree ≤ d

variable {d : ℕ} {p q : ℝ[X]} {L S W : Constraints} {x : ℝ}

theorem strict.weak (h : strict L x) : weak L x := fun _ hq => (h _ hq).le

@[simp] theorem weak_cons : weak (q :: L) x ↔ 0 ≤ q.eval x ∧ weak L x := List.forall_mem_cons
@[simp] theorem strict_cons : strict (q :: L) x ↔ 0 < q.eval x ∧ strict L x := List.forall_mem_cons
@[simp] theorem low_cons : low d (q :: L) ↔ q.natDegree ≤ d ∧ low d L := List.forall_mem_cons

@[simp] theorem weak_append : weak (S ++ W) x ↔ weak S x ∧ weak W x := by
  simp [weak, or_imp, forall_and]
@[simp] theorem strict_append : strict (S ++ W) x ↔ strict S x ∧ strict W x := by
  simp [strict, or_imp, forall_and]
@[simp] theorem low_append : low d (S ++ W) ↔ low d S ∧ low d W := by
  simp [low, or_imp, forall_and]

@[effect] theorem can_weak :
    Can (SYMB D, INPUT L x, D.write (weak L x)) := by
  unfold weak
  eff

@[effect] theorem can_strict :
    Can (SYMB D, INPUT L x, D.write (strict L x)) := by
  unfold strict
  eff

/-! ## Positive pseudo-remainder -/

private def cut (p : ℝ[X]) (n i : ℕ) (q : ℝ[X]) : ℝ[X] :=
  let a := p.coeff n
  C (a^2) * q - p * monomial i (a * q.coeff (n+i))

private def pseudo (p : ℝ[X]) (n : ℕ) : ℕ → ℝ[X] → ℝ[X]
  | 0, q => q
  | i+1, q => pseudo p n i (cut p n i q)

private theorem degree_cut {i : ℕ} (hp : p.natDegree = d+1)
    (hq : q.natDegree ≤ d+i+1) :
    (cut p (d+1) i q).natDegree ≤ d+i := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold cut
  dsimp only
  rw [show d+i+1+j = d+1+j+i by omega, coeff_sub, coeff_mul_monomial, coeff_C_mul]
  cases j with
  | zero => rw [Nat.add_zero, pow_two, mul_assoc, sub_self]
  | succ j =>
    rw [coeff_eq_zero_of_natDegree_lt (p := q) (n := d+1+j.succ+i) (by omega),
        coeff_eq_zero_of_natDegree_lt (p := p) (n := d+1+j.succ) (by omega)]
    simp

private theorem degree_pseudo {k : ℕ} (hp : p.natDegree = d+1)
    (hq : q.natDegree ≤ d+k) : (pseudo p (d+1) k q).natDegree ≤ d := by
  induction k generalizing q with
  | zero => simpa [pseudo]
  | succ i ih => rw [pseudo]; exact ih (degree_cut hp hq)

private theorem sign_pseudo (hp : p.natDegree = d+1)
    (hx : p.eval x = 0) (k : ℕ) :
    (0 < q.eval x ↔ 0 < (pseudo p (d+1) k q).eval x) ∧
    (0 ≤ q.eval x ↔ 0 ≤ (pseudo p (d+1) k q).eval x) := by
  have ha : 0 < p.coeff (d+1) ^ 2 := by
    apply sq_pos_of_ne_zero
    rw [← hp, coeff_natDegree, leadingCoeff_ne_zero]
    intro h
    simp [h] at hp
  induction k generalizing q with
  | zero => simp [pseudo]
  | succ i ih =>
    rw [pseudo, ← ih.1, ← ih.2]
    simp [cut, hx, mul_pos_iff_of_pos_left ha, mul_nonneg_iff_of_pos_left ha]

@[local effect] private theorem can_pseudo :
    Can (ALL [ERep ℝ], ringOps ℝ ⟶ₑ getE pseudo) := by
  eff_intro' p n
  eff_apply can_nat_induction
  · eff_intro q
    rw [pseudo]
    eff
  · eff_intro i ih q
    rw [pseudo]
    unfold cut
    eff

/-- Reduce constraints modulo p. Unconditional algorithm (important
because the degree can only be tested symbolically); specification
conditional on the expected degree. -/
theorem reduce :
    Can (ALL [ERep ℝ], ringOps ℝ ⟶ₑ
      INPUT (d : ℕ) (p : ℝ[X]) (L : Constraints),
        FIND L' : Constraints, p.natDegree = d+1 →
          low d L' ∧ ∀ x, p.eval x = 0 →
            (strict L x ↔ strict L' x) ∧ (weak L x ↔ weak L' x)) := by
  eff_intro' d p
  eff_list_induction q L ih
  · eff_use []
    · eff
    · simp [low]
  · eff_obtain L' h := ih
    eff_obtain k hk := Poly.can_bound ℝ q
    · eff
    eff_use pseudo p (d+1) k q :: L'
    · eff
    · intro hp
      obtain ⟨lo, tr⟩ := h hp
      refine ⟨low_cons.mpr ⟨degree_pseudo hp (by omega), lo⟩, fun x hx => ?_⟩
      obtain ⟨s, w⟩ := tr x hx
      obtain ⟨a, b⟩ := sign_pseudo (q := q) hp hx k
      simp only [strict_cons, weak_cons, s, w, a, b, and_self, iff_self]

/-! ## Refinement into weak sign cells -/

/-- Closed under differentiation up to sign. -/
def Saturated (L : Constraints) : Prop :=
  ∀ q ∈ L, derivative q = 0 ∨ derivative q ∈ L ∨ -derivative q ∈ L

theorem Saturated.append (hl : Saturated S) (hr : Saturated W) : Saturated (S ++ W) := by
  intro q h
  simp only [List.mem_append] at h ⊢
  rcases h with h|h
  · rcases hl q h with h|h|h
    · exact .inl h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inr (.inl h))
  · rcases hr q h with h|h|h
    · exact .inl h
    · exact .inr (.inl (.inr h))
    · exact .inr (.inr (.inr h))

theorem Saturated.cons (hl : Saturated L)
    (h : derivative q ∈ L ∨ -derivative q ∈ L) : Saturated (q :: L) := by
  intro r hr
  simp only [List.mem_cons] at hr ⊢
  rcases hr with rfl|hr
  · exact .inr (h.imp Or.inr Or.inr)
  · exact (hl r hr).imp_right fun h' => h'.imp Or.inr Or.inr

def chains : ℕ → ℝ[X] → List Constraints
  | 0, q => [[q]]
  | d+1, q => (chains d (derivative q) ++ chains d (-derivative q)).map (q :: ·)

def cells (d : ℕ) : Constraints → List Constraints
  | [] => [[]]
  | q :: L => (chains d q).flatMap fun c => (cells d L).map (c ++ ·)

theorem chains_spec (hq : q.natDegree ≤ d) (hL : L ∈ chains d q) :
    q ∈ L ∧ low d L ∧ Saturated L := by
  induction d generalizing q L with
  | zero =>
    simp [chains] at hL
    simp [hL, low, Saturated, derivative_eq_zero, Nat.eq_zero_of_le_zero hq]
  | succ d ih =>
    have hd : (derivative q).natDegree ≤ d :=
      (natDegree_derivative_le q).trans (by omega)
    rw [chains, List.mem_map] at hL
    obtain ⟨L, hL, rfl⟩ := hL
    have h : (derivative q ∈ L ∨ -derivative q ∈ L) ∧ low d L ∧ Saturated L := by
      rw [List.mem_append] at hL
      rcases hL with h|h
      · exact (ih hd h).imp_left Or.inl
      · exact (ih (by simpa) h).imp_left Or.inr
    exact ⟨List.mem_cons_self, low_cons.mpr ⟨hq, fun _ hx => Nat.le_succ_of_le (h.2.1 _ hx)⟩,
      h.2.2.cons h.1⟩

theorem cells_spec (hl : low d L) (h : S ∈ cells d L) :
    L ⊆ S ∧ low d S ∧ Saturated S := by
  induction L generalizing S with
  | nil =>
    simp [cells] at h
    simp [h, low, Saturated]
  | cons q L ih =>
    rw [low_cons] at hl
    simp only [cells, List.mem_flatMap, List.mem_map] at h
    obtain ⟨c, hc, t, ht, rfl⟩ := h
    obtain ⟨qc, lc, sc⟩ := chains_spec hl.1 hc
    obtain ⟨sub, lt, st⟩ := ih hl.2 ht
    refine ⟨?_, low_append.mpr ⟨lc, lt⟩, sc.append st⟩
    intro z hz
    rw [List.mem_append]
    rcases List.mem_cons.mp hz with rfl|hz
    · exact .inl qc
    · exact .inr (sub hz)

theorem chains_cover (d : ℕ) (hq : 0 ≤ q.eval x) :
    ∃ c ∈ chains d q, weak c x := by
  induction d generalizing q with
  | zero => simp [chains, weak, hq]
  | succ d ih =>
    rw [chains]
    rcases le_total 0 ((derivative q).eval x) with h|h
    · obtain ⟨c, hc, w⟩ := ih h
      exact ⟨q :: c, List.mem_map.mpr ⟨c, List.mem_append_left _ hc, rfl⟩, weak_cons.mpr ⟨hq, w⟩⟩
    · obtain ⟨c, hc, w⟩ := ih (q := -derivative q) (by simpa)
      exact ⟨q :: c, List.mem_map.mpr ⟨c, List.mem_append_right _ hc, rfl⟩, weak_cons.mpr ⟨hq, w⟩⟩

theorem cells_cover (d : ℕ) (h : weak L x) :
    ∃ c ∈ cells d L, weak c x := by
  induction L with
  | nil => simp [cells, h]
  | cons q L ih =>
    rw [weak_cons] at h
    obtain ⟨c, hc, w⟩ := chains_cover d h.1
    obtain ⟨t, ht, w'⟩ := ih h.2
    rw [cells]
    exact ⟨c ++ t, List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨t, ht, rfl⟩⟩, weak_append.mpr ⟨w, w'⟩⟩

@[effect] theorem can_chains :
    Can (ALL [ERep ℝ], ringOps ℝ ⟶ₑ getE chains) := by
  eff_intro' +_
  eff_apply can_nat_induction
  · eff_intro q
    rw [chains]
    eff
  · eff_intro d _ q
    rw [chains]
    eff

@[effect] theorem can_cells :
    Can (ALL [ERep ℝ], ringOps ℝ ⟶ₑ getE cells) := by
  eff_intro' d
  eff_list_induction q L _ <;> rw [cells] <;> eff

/-! ## Weak cells have the strict interpolation property -/

open Set Filter Topology

/-- If two points satisfy the weak constraints of a saturated list,
all points strictly between satisfy the nonzero constraints strictly. -/
theorem Saturated.positive {a b : ℝ} (sat : Saturated L)
    (ha : weak L a) (hb : weak L b)
    {q : ℝ[X]} {x : ℝ} (h : q ∈ L) (hq : q ≠ 0) (hx : x ∈ Ioo a b) :
    0 < q.eval x := by
  by_cases hd : q.natDegree = 0
  · have := ha q h
    rw [eq_C_of_natDegree_eq_zero hd] at hq this ⊢
    rw [eval_C] at this ⊢
    exact this.lt_of_ne (fun e => hq (by rw [← e, map_zero]))
  have dne := derivative_ne_zero.mpr hd
  have dlt := natDegree_derivative_lt hd
  have hab := (hx.1.trans hx.2).le
  rcases (sat q h).resolve_left dne with d | d
  · have m : StrictMonoOn (fun t => q.eval t) (Icc a b) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) q.continuous.continuousOn
      rw [interior_Icc]
      intro y hy
      rw [q.deriv]
      exact Saturated.positive sat ha hb d dne hy
    exact (ha q h).trans_lt (m (left_mem_Icc.mpr hab) (Ioo_subset_Icc_self hx) hx.1)
  · have m : StrictAntiOn (fun t => q.eval t) (Icc a b) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) q.continuous.continuousOn
      rw [interior_Icc]
      intro y hy
      rw [q.deriv]
      simpa using Saturated.positive sat ha hb d (neg_ne_zero.mpr dne) hy
    exact (hb q h).trans_lt (m (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab) hx.2)
termination_by q.natDegree
decreasing_by all_goals simpa using dlt

def zone (L : Constraints) : Set ℝ := Icc (-1) 1 ∩ {x | weak L x}

def Positive (p : ℝ[X]) (L : Constraints) : Prop :=
  ∃ x ∈ zone L, 0 < p.eval x

theorem Saturated.crossing (sat : Saturated L)
    (pos : Positive p L) (neg : Positive (-p) L) :
    ∃ x ∈ Ioo (-1 : ℝ) 1, p.eval x = 0 ∧ ∀ q ∈ L, q ≠ 0 → 0 < q.eval x := by
  obtain ⟨b, ⟨hb, wb⟩, pos⟩ := pos
  obtain ⟨a, ⟨ha, wa⟩, neg⟩ := neg
  rw [eval_neg, neg_pos] at neg
  rcases le_total a b with h|h
  · obtain ⟨x, hx, e⟩ := intermediate_value_Ioo h p.continuous.continuousOn ⟨neg, pos⟩
    exact ⟨x, Ioo_subset_Ioo ha.1 hb.2 hx, e, fun _ m n => sat.positive wa wb m n hx⟩
  · obtain ⟨x, hx, e⟩ := intermediate_value_Ioo' h p.continuous.continuousOn ⟨neg, pos⟩
    exact ⟨x, Ioo_subset_Ioo hb.1 ha.2 hx, e, fun _ m n => sat.positive wb wa m n hx⟩

/-! ## Extrema -/

theorem compact (L : Constraints) : IsCompact (zone L) := by
  apply isCompact_Icc.inter_right
  simp only [weak, ofPred_forall]
  exact isClosed_iInter fun q => isClosed_iInter fun _ => isClosed_le continuous_const q.continuous

def Active (L : Constraints) (x : ℝ) : Prop :=
  ∃ q ∈ L, q ≠ 0 ∧ q.eval x = 0

theorem weak.eventually (h : weak L x) (na : ¬ Active L x) :
    ∀ᶠ t in 𝓝 x, weak L t := by
  induction L with
  | nil => simp [weak]
  | cons q L ih =>
    rw [weak_cons] at h
    have hL := ih h.2 (fun ⟨r, m, p⟩ => na ⟨r, List.mem_cons_of_mem _ m, p⟩)
    have hq : ∀ᶠ t in 𝓝 x, 0 ≤ q.eval t := by
      by_cases q0 : q = 0
      · simp [q0]
      · have : 0 < q.eval x := h.1.lt_of_ne (fun e => na ⟨q, List.mem_cons_self, q0, e.symm⟩)
        exact q.continuous.continuousAt.eventually (le_mem_nhds this)
    simp only [weak_cons]
    exact hq.and hL

/-- At a maximum (on the zone, internal to (-1, 1)), we find either an
active constraint or a root of the derivative. -/
theorem active_of_max (hx : x ∈ Ioo (-1 : ℝ) 1) (h : weak L x)
    (hp : p.natDegree ≠ 0) (m : IsMaxOn (fun y => p.eval y) (zone L) x) :
    Active (derivative p :: L) x := by
  by_cases ha : Active L x
  · obtain ⟨r, hr, e⟩ := ha
    exact ⟨r, List.mem_cons_of_mem _ hr, e⟩
  refine ⟨derivative p, List.mem_cons_self, derivative_ne_zero.mpr hp, ?_⟩
  have hz : zone L ∈ 𝓝 x :=
    inter_mem (Icc_mem_nhds hx.1 hx.2) (h.eventually ha)
  exact (m.isLocalMax hz).hasDerivAt_eq_zero (p.hasDerivAt x)

/-- A root not hitting the candidate list implies that the positive sign
is attained. -/
theorem positive_of_root (hx : x ∈ Ioo (-1 : ℝ) 1) (h : weak L x)
    (hp : p.natDegree ≠ 0) (e : p.eval x = 0) (na : ¬ Active (derivative p :: L) x) :
    Positive p L := by
  by_contra n
  exact na (active_of_max hx h hp (fun y hy => e.ge.trans' (le_of_not_gt (fun pos => n ⟨y, hy, pos⟩))))

theorem Active.neg_head (h : Active (-q :: L) x) : Active (q :: L) x := by
  obtain ⟨r, m, ne, e⟩ := h
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨q, List.mem_cons_self, by simpa using ne, by simpa using e⟩
  · exact ⟨r, List.mem_cons_of_mem _ m, ne, e⟩

/-! ## The root query algorithm

We ask whether p has a real root with sign constraints. The algorithm
works in the open interval (-1, 1). Recurse on the degree bound for p.

* For each possible positive exact degree d+1, we can safely use
  (positive) pseudo-division by p on the constraints, so that their
  degrees are reduced to ≤ d.
* Refine the weak constraints (including the weak versions of the strict
  ones) with sign constraints on all derivatives to get "cells" with the
  strict interpolation property.
* Within each such cell, ask directly about roots where a constraint is
  active or p' vanishes, by recursion since all these degrees are smaller.
* The only other case: a crossing. If there is a root not already caught,
  it is neither a max nor a min of p, so p takes both signs in the cell.
  If p takes both signs in the cell, there is a root strictly satisfying
  all nonzero constraints in the cell (so check the equations required
  strict aren't zero polynomials).
* Positivity somewhere can be tested on compact sets, again by recursion,
  as an extremum is attained at an active constraint, zero of the derivative,
  or endpoint.
-/

def HasRoot (p : ℝ[X]) (S W : Constraints) : Prop :=
  ∃ x ∈ Ioo (-1 : ℝ) 1, p.eval x = 0 ∧ strict S x ∧ weak W x

def Query (d : ℕ) (p : ℝ[X]) (S W : Constraints) : Prop :=
  p ≠ 0 ∧ p.natDegree ≤ d ∧ HasRoot p S W

def PosTest (d : ℕ) (p : ℝ[X]) (L : Constraints) : Prop :=
  (weak L (-1) ∧ 0 < p.eval (-1)) ∨
  (weak L 1 ∧ 0 < p.eval 1) ∨
  ∃ q ∈ derivative p :: L, Query d q [p] L

theorem low.candidates (hl : low d L) (hp : p.natDegree = d+1) :
    low d (derivative p :: L) :=
  low_cons.mpr ⟨(natDegree_derivative_le _).trans (by omega), hl⟩

theorem posTest_iff (hp : p.natDegree = d+1) (hl : low d L) :
    PosTest d p L ↔ Positive p L := by
  have le : (-1 : ℝ) ≤ 1 := (neg_nonpos.mpr zero_le_one).trans zero_le_one
  constructor
  · rintro (⟨h, pos⟩ | ⟨h, pos⟩ | ⟨q, _, _, _, x, hx, _, s, w⟩)
    · exact ⟨_, ⟨left_mem_Icc.mpr le, h⟩, pos⟩
    · exact ⟨_, ⟨right_mem_Icc.mpr le, h⟩, pos⟩
    · exact ⟨x, ⟨Ioo_subset_Icc_self hx, w⟩, s p List.mem_cons_self⟩
  · rintro ⟨y, hy, pos⟩
    obtain ⟨x, ⟨hx, w⟩, m⟩ :=
      (compact L).exists_isMaxOn ⟨y, hy⟩ p.continuous.continuousOn
    have xp : 0 < p.eval x := pos.trans_le (m hy)
    rcases hx.1.eq_or_lt with e|x1
    · exact .inl (e.symm ▸ And.intro w xp)
    rcases hx.2.eq_or_lt with e|x2
    · exact .inr (.inl (e ▸ And.intro w xp))
    obtain ⟨q, hq, n, z⟩ := active_of_max ⟨x1, x2⟩ w (by omega) m
    exact .inr (.inr ⟨q, hq, n, hl.candidates hp _ hq, x, ⟨x1, x2⟩, z, by simp [strict, xp], w⟩)

def CellTest (d : ℕ) (p : ℝ[X]) (S L : Constraints) : Prop :=
  (∃ q ∈ derivative p :: L, Query d q S (p :: -p :: L)) ∨
  ((∀ q ∈ S, q ≠ 0) ∧ PosTest d p L ∧ PosTest d (-p) L)

theorem cellTest_iff (hp : p.natDegree = d+1)
    (hl : low d L) (sat : Saturated L) (hs : S ⊆ L) :
    CellTest d p S L ↔ HasRoot p S L := by
  rw [CellTest, posTest_iff hp hl, posTest_iff (by simpa) hl]
  constructor
  · rintro (⟨q, _, _, _, x, hx, _, s, w⟩ | ⟨nz, pos, neg⟩)
    · simp only [weak_cons, eval_neg, Left.nonneg_neg_iff] at w
      exact ⟨x, hx, w.2.1.antisymm w.1, s, w.2.2⟩
    · obtain ⟨x, hx, e, f⟩ := sat.crossing pos neg
      refine ⟨x, hx, e, fun q m => f q (hs m) (nz q m), fun q m => ?_⟩
      by_cases z : q = 0
      · simp [z]
      · exact (f q m z).le
  · rintro ⟨x, hx, e, s, w⟩
    by_cases a : Active (derivative p :: L) x
    · obtain ⟨q, hq, n, z⟩ := a
      exact .inl ⟨q, hq, n, hl.candidates hp _ hq, x, hx, z, s, by simp [e, w]⟩
    have pd : p.natDegree ≠ 0 := by omega
    refine Or.inr ⟨?_, positive_of_root hx w pd e a, ?_⟩
    · rintro q hq rfl
      simpa using s _ hq
    · apply positive_of_root hx w (by simpa) (by simp [e])
      rw [map_neg]
      exact fun h => a h.neg_head

def Test (d : ℕ) (p : ℝ[X]) (S W : Constraints) : Prop :=
  ∃ L ∈ cells d (S ++ W), CellTest d p S L

theorem test_iff (hp : p.natDegree = d+1) (hs : low d S) (hw : low d W) :
    Test d p S W ↔ HasRoot p S W := by
  have lo := low_append.mpr ⟨hs, hw⟩
  constructor
  · rintro ⟨L, m, t⟩
    obtain ⟨sub, lo', sat⟩ := cells_spec lo m
    obtain ⟨x, hx, e, s, w⟩ := (cellTest_iff hp lo' sat
      (show S ⊆ L from fun _ h => sub (List.mem_append_left _ h))).mp t
    exact ⟨x, hx, e, s, fun q h => w q (sub (List.mem_append_right _ h))⟩
  · rintro ⟨x, hx, e, s, w⟩
    obtain ⟨L, m, w'⟩ := cells_cover d (weak_append.mpr ⟨s.weak, w⟩)
    obtain ⟨sub, lo', sat⟩ := cells_spec lo m
    exact ⟨L, m, (cellTest_iff hp lo' sat
      (show S ⊆ L from fun _ h => sub (List.mem_append_left _ h))).mpr ⟨x, hx, e, s, w'⟩⟩

theorem query_zero : ¬ Query 0 p S W := by
  rintro ⟨hp, h, x, _, e, _⟩
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)] at hp e
  rw [eval_C] at e
  exact hp (by rw [e, map_zero])

@[effect] theorem can_query :
    Can (SYMB D, INPUT d p S W, D.write (Query d p S W)) := by
  eff_intro' D
  eff_apply can_nat_induction
  · simp only [query_zero]
    eff
  eff_intro d ih p S W
  eff_obtain S' hs := reduce d p S
  · eff
  · eff
  · eff
  · eff
  eff_obtain W' hw := reduce d p W
  · eff
  · eff
  · eff
  · eff
  describe Query d p S W ∨ (p.natDegree = d+1 ∧ Test d p S' W')
  · constructor
    · rintro ⟨n, b, r⟩
      rcases b.lt_or_eq with lt|eq
      · exact .inl ⟨n, Nat.le_of_lt_succ lt, r⟩
      · obtain ⟨x, hx, e, s, w⟩ := r
        exact .inr ⟨eq, (test_iff eq (hs eq).1 (hw eq).1).mpr
          ⟨x, hx, e, ((hs eq).2 x e).1.mp s, ((hw eq).2 x e).2.mp w⟩⟩
    · rintro (⟨n, b, r⟩|⟨eq, t⟩)
      · exact ⟨n, Nat.le_succ_of_le b, r⟩
      · obtain ⟨x, hx, e, s, w⟩ := (test_iff eq (hs eq).1 (hw eq).1).mp t
        refine ⟨?_, eq.le, x, hx, e, ((hs eq).2 x e).1.mpr s, ((hw eq).2 x e).2.mpr w⟩
        intro z
        simp [z] at eq
  · unfold Test CellTest PosTest
    eff

@[effect] theorem can_hasRoot_nonzero :
    Can (SYMB D, INPUT p S W, D.write (p ≠ 0 ∧ HasRoot p S W)) := by
  eff_intro' D p S W
  eff_obtain n hn := Poly.can_bound ℝ p
  · eff
  describe Query n p S W
  · simp [Query, hn]
  · eff

/-! ## General sign queries on an interval

Reduce to the root query by maximizing a suitable product. -/

def Feasible (S W : Constraints) : Prop :=
  ∃ x ∈ Ioo (-1 : ℝ) 1, strict S x ∧ weak W x

theorem denom_pos (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - x^2 :=
  sub_pos.mpr ((sq_lt_one_iff_abs_lt_one x).mpr (abs_lt.mpr hx))

theorem feasible_iff :
    Feasible S W ↔
      ∃ q ∈ derivative ((1 - X^2) * S.prod) :: (S ++ W), q ≠ 0 ∧ HasRoot q S W := by
  refine ⟨?_, fun ⟨_, _, _, x, hx, _, s, w⟩ => ⟨x, hx, s, w⟩⟩
  rintro ⟨y, hy, s, w⟩
  let p := (1 - X^2) * S.prod
  have val (t : ℝ) : p.eval t = (1 - t^2) * (S.map (evalRingHom t)).prod := by
    rw [← map_list_prod]
    simp [p]
  have pos : 0 < p.eval y := by
    rw [val]
    apply mul_pos (denom_pos hy)
    apply List.prod_pos
    intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    exact s q hq
  have top : p.eval 1 = 0 := by simp [val]
  have pd : p.natDegree ≠ 0 := by
    intro h
    rw [eq_C_of_natDegree_eq_zero h, eval_C] at pos top
    exact pos.ne' top
  have mem : y ∈ zone (S ++ W) := ⟨Ioo_subset_Icc_self hy, weak_append.mpr ⟨s.weak, w⟩⟩
  obtain ⟨x, ⟨hx, weak⟩, m⟩ :=
    (compact _).exists_isMaxOn ⟨y, mem⟩ p.continuous.continuousOn
  have nz : p.eval x ≠ 0 := (pos.trans_le (m mem)).ne'
  have xi : x ∈ Ioo (-1 : ℝ) 1 :=
    ⟨hx.1.lt_of_ne (fun h => nz (by simp [val, ← h])), hx.2.lt_of_ne (fun h => nz (by rw [h, top]))⟩
  obtain ⟨q, hq, n, e⟩ := active_of_max xi weak pd m
  replace weak := weak_append.mp weak
  refine ⟨q, hq, n, x, xi, e, ?_, weak.2⟩
  intro r hr
  apply (weak.1 r hr).lt_of_ne
  intro h
  have z : (S.map (evalRingHom x)).prod = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨r, hr, h.symm⟩)
  exact nz (by rw [val, z, mul_zero])

@[effect] theorem can_feasible :
    Can (SYMB D, INPUT S W, D.write (Feasible S W)) := by
  eff_intro' D S W
  rw [feasible_iff]
  eff

end OAI.NumberTheory.Transcendence.Effective.RealQE
