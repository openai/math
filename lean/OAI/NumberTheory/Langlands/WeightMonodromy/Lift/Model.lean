module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Contact
public import OAI.NumberTheory.Langlands.Cp.SenBasic
public import OAI.NumberTheory.Langlands.PadicLocalField
public import OAI.NumberTheory.Langlands.LocalFieldDegree

/-!
# Finite models of the arithmetic tube

Basic definition. A model is specified by an algebraic uniformizer
(suitable norm condition with respect to the inertial degree). The
product of distances to conjugates defines depth. Points of depth at
least `h` have `prodDist ≤ radius p h`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

variable {p : ℕ} [Fact p.Prime]

abbrev inertia (p : ℕ) [Fact p.Prime] : Subgroup (Gp p) := AbsGal.inertia ℚ_[p]

/-- Finite model specified by a uniformizer and all its inertial conjugates.
The normalized valuation of `pi` is the reciprocal of the orbit size. -/
structure Model (p : ℕ) [Fact p.Prime] where
  pi : Cp p
  alg : pi ∈ Set.range (algebraMap (QpBar p) (Cp p))
  roots : Finset (Cp p)
  mem : ∀ x, x ∈ roots ↔ ∃ g ∈ inertia p, g • pi = x
  norm_eq : ‖pi‖ ^ roots.card = (p : ℝ)⁻¹

/-- Absolute value of `p^h`. -/
def radius (p h : ℕ) : ℝ := (p : ℝ)⁻¹ ^ h

variable (p)

lemma prime_gt : 1 < (p : ℝ) := by
  exact_mod_cast (Fact.out : p.Prime).one_lt

lemma prime_pos : 0 < (p : ℝ) :=
  zero_lt_one.trans (prime_gt p)

lemma prime_inv_pos : 0 < (p : ℝ)⁻¹ :=
  inv_pos.mpr (prime_pos p)

lemma prime_inv_lt : (p : ℝ)⁻¹ < 1 :=
  (inv_lt_one₀ (prime_pos p)).mpr (prime_gt p)

lemma norm_prime : ‖(p : Cp p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (Cp p)), norm_algebraMap', Padic.norm_p]

lemma radius_pos (h : ℕ) : 0 < radius p h :=
  pow_pos (prime_inv_pos p) _

lemma norm_pow_prime (h : ℕ) : ‖(p : Cp p) ^ h‖ = radius p h := by
  rw [norm_pow, norm_prime]; rfl

lemma radius_le_one (h : ℕ) : radius p h ≤ 1 :=
  pow_le_one₀ (prime_inv_pos p).le (prime_inv_lt p).le

omit [Fact p.Prime] in
lemma radius_one : radius p 1 = (p : ℝ)⁻¹ :=
  pow_one _

lemma radius_strictAnti : StrictAnti (radius p) :=
  fun _ _ h => pow_lt_pow_right_of_lt_one₀ (prime_inv_pos p) (prime_inv_lt p) h

lemma radius_lt {h : ℕ} (hh : 1 < h) : radius p h < (p : ℝ)⁻¹ :=
  (radius_strictAnti p hh).trans_eq (radius_one p)

variable {p}

lemma norm_action (g : Gp p) (x : Cp p) : ‖g • x‖ = ‖x‖ := by
  rw [← dist_zero_right, ← smul_zero g, dist_smul, dist_zero_right]

namespace Model

variable (m : Model p)

lemma smul_mem {g : Gp p} (hg : g ∈ inertia p) : g • m.pi ∈ m.roots :=
  (m.mem _).mpr ⟨g, hg, rfl⟩

lemma pi_mem : m.pi ∈ m.roots :=
  (m.mem _).mpr ⟨1, (inertia p).one_mem, one_smul _ _⟩

lemma nonempty : m.roots.Nonempty :=
  ⟨_, m.pi_mem⟩

lemma card_pos : 0 < m.roots.card :=
  Finset.card_pos.mpr m.nonempty

lemma norm_pos : 0 < ‖m.pi‖ := by
  refine (norm_nonneg _).lt_of_ne fun h => (prime_inv_pos p).ne ?_
  rw [← m.norm_eq, ← h, zero_pow m.card_pos.ne']

lemma norm_lt : ‖m.pi‖ < 1 := by
  by_contra! h
  exact (m.norm_eq.trans_lt (prime_inv_lt p)).not_ge (one_le_pow₀ h)

lemma norm_roots (a : Cp p) (ha : a ∈ m.roots) : ‖a‖ = ‖m.pi‖ := by
  obtain ⟨g, _, rfl⟩ := (m.mem _).mp ha
  exact norm_action ..

end Model

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
