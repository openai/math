module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Interpolation

/-! Pitch dictionary -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source

open Filter
open scoped Topology ComplexConjugate
open scoped Classical InnerProductSpace

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace Model

variable (m : Model ℓ)
variable (p : Nat.Primes)

abbrev V := EuclideanSpace ℂ (m.T p)

def tone (i) := m.σ (m.ν p i)

lemma tone_inj : Function.Injective (m.tone p) :=
  m.σ.injective.comp (m.ν_injective p)

lemma tone_unit (i) : ‖m.tone p i‖ = 1 := m.unit (m.ν_mem p i)

lemma tone_ne (i) : m.tone p i ≠ 0 :=
  norm_ne_zero_iff.mp (by simp [m.tone_unit])

lemma tone_conj (i) : conj (m.tone p i) = (m.tone p i)⁻¹ := by
  simp [Complex.inv_def, Complex.normSq_eq_norm_sq, m.tone_unit]

def gain (i) := Real.sqrt (((m.L p).count (m.ν p i) : ℝ) / m.n)

lemma gain_pos (i) : 0 < m.gain p i := by
  have := Multiset.count_pos.mpr (m.ν_mem p i)
  have := m.pos
  unfold gain
  positivity

def vec (j : ℤ) : m.V p :=
  WithLp.toLp _ (fun i ↦ (m.gain p i : ℂ) * m.tone p i ^ j)

set_option backward.isDefEq.respectTransparency.types false in
lemma bag (f : A → ℂ) :
    ((m.L p).map f).sum =
      ∑ i, (m.L p).count (m.ν p i) * f (m.ν p i) := by
  let I : Multiset A →+ ℂ := ⟨⟨fun s ↦ (s.map f).sum, by simp⟩, by simp⟩
  have e := congrArg I (m.L p).toFinset_sum_count_nsmul_eq
  rw [map_sum] at e
  simp_rw [map_nsmul] at e
  change I _ = _
  rw [← e, ← Finset.sum_attach]
  simpa [I, ν, nodes, r, T] using! ((m.L p).toFinset.equivFin.symm.sum_comp
    (fun x ↦ ((m.L p).count x.val : ℂ) * f x.val)).symm

lemma gram (i j) : ⟪m.vec p i, m.vec p j⟫_ℂ = m.s.rho p (j - i) := by
  have dn : (m.n : ℂ) ≠ 0 := by exact_mod_cast m.pos.ne'
  apply mul_left_cancel₀ dn
  rw [m.rho, m.bag, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have eq : m.n * (m.gain p t : ℂ) ^ 2 = ((m.L p).count (m.ν p t) : ℂ) := by
    rw [gain, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast; field_simp
  rw [← eq, show m.σ _ = m.tone p t by rfl, zpow_sub₀ (m.tone_ne p t)]
  simp [vec, m.tone_conj]
  ring

set_option backward.isDefEq.respectTransparency.types false in
lemma block (j) (a : m.T p → ℂ) (k : m.T p) :
    (∑ t, a t • m.vec p (j + t.val)) k =
      m.vec p j k * ∑ t, a t * m.tone p k ^ t.val := by
  simp [vec, zpow_add₀ (m.tone_ne p k), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma vec_ne (j) (k) : m.vec p j k ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (m.gain_pos p k).ne') (zpow_ne_zero _ (m.tone_ne p k))

lemma lin (j : ℤ) : LinearIndependent ℂ (fun t : m.T p ↦ m.vec p (j + t.val)) := by
  rw [Fintype.linearIndependent_iff]
  intro a h
  suffices a = 0 by simp [this]
  refine vdm (m.tone_inj p) fun k ↦ ?_
  have e := m.block p j a k
  rw [h] at e
  simpa [m.vec_ne] using e.symm

def basis (j : ℤ) : Module.Basis (m.T p) ℂ (m.V p) :=
  Module.Basis.mk (m.lin p j) (by
    have : Nonempty (m.T p) := ⟨⟨_, m.r_pos p⟩⟩
    exact ((m.lin p j).span_eq_top_of_card_eq_finrank (by simp [V])).ge)

theorem basis_eq (j t) : m.basis p j t = m.vec p (j + t.val) := by simp [basis]

@[expose] def coord (j i : ℤ) (t : m.T p) : ℂ := (m.basis p j).repr (m.vec p i) t

set_option backward.isDefEq.respectTransparency.types false in
lemma coord_eq (j i k) : ∑ t, m.coord p j i t * m.tone p k ^ t.val = m.tone p k ^ (i - j) := by
  apply mul_left_cancel₀ (m.vec_ne p j k)
  rw [← block]
  have : ∑ t, m.coord p j i t • m.vec p (j + t.val) = m.vec p i := by
    simpa only [basis_eq, coord] using (m.basis p j).sum_repr (m.vec p i)
  rw [this]
  simp only [vec, WithLp.ofLp_toLp, mul_assoc, ← zpow_add₀ (m.tone_ne p k)]
  rw [add_sub_cancel]

lemma bounded (hp : p ∈ m.s.good) : ∃ C, ∀ j i t, ‖m.coord p j i t‖ ≤ C := by
  let L (t) := ((m.basis p 0).coord t).toContinuousLinearMap
  obtain ⟨C, h⟩ := (Set.finite_range (fun t ↦ ‖L t‖)).bddAbove
  refine ⟨C, fun j i t ↦ ?_⟩
  have e : m.coord p j i = m.coord p 0 (i - j) :=
    vdm (m.tone_inj p) (by intro k; rw [coord_eq, coord_eq, sub_zero])
  rw [e]
  apply ((L t).le_opNorm (m.vec p (i - j))).trans
  have n : ‖m.vec p (i - j)‖ = 1 := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), m.gram, sub_self, m.valid.zero p hp]
    simp
  rw [n, mul_one]
  exact h ⟨t, rfl⟩

-- The complex coordinates from our dictionary basis (or conjugates)
-- arise from algebraic interpolation.
set_option backward.isDefEq.respectTransparency.types false in
lemma express_coeff (b : Ori) (i j : ℤ) :
    ∃ a : m.T p → A, (∀ t, Small (p.val ^ (m.w * (m.n * (i - j).natAbs)))
      (2 ^ (m.n * (i - j).natAbs)) (a t)) ∧
      (∀ z ∈ m.L p, ∑ t, a t * (z ^ sign b) ^ (j + t.val - i) = 1) ∧
      (∀ t, m.σ (a t) = b.act (m.coord p j i t)) := by
  obtain ⟨a, s, e⟩ := m.interp p b (i - j) _ le_rfl
  refine ⟨a, s, fun z hz ↦ ?_, ?_⟩
  · have n : z ^ sign b ≠ 0 := zpow_ne_zero _ (m.nz hz)
    apply mul_right_cancel₀ (zpow_ne_zero (i - j) n)
    rw [one_mul, Finset.sum_mul]
    refine Eq.trans ?_ (e z hz)
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [mul_assoc, ← zpow_add₀ n, show j + t.val - i + (i - j) = t.val by omega, zpow_natCast]
  let x (k) := m.tone p k ^ sign b
  have inj : Function.Injective x := by
    intro k l eq
    apply m.tone_inj p
    cases b <;> simpa [x, sign] using eq
  rw [← funext_iff]
  refine vdm inj fun k ↦ ?_
  have eq : ∑ t, m.σ (a t) * x k ^ t.val = x k ^ (i - j) := by
    simpa [x, tone] using congrArg m.σ (e _ (m.ν_mem p k))
  rw [eq]
  cases b
  · simpa [x, sign, Ori.act, m.tone_conj] using congrArg (starRingEnd ℂ)
      (m.coord_eq p j i k).symm
  · simpa [x, sign, Ori.act] using (m.coord_eq p j i k).symm

lemma expr_rents (b : Ori) (i j : ℤ) (a : m.T p → A)
    (e : ∀ z ∈ m.L p, ∑ t, a t * (z ^ sign b) ^ (j + t.val - i) = 1)
    (t) : m.Rent p (sign b * (j + t.val - i)) (a t) := by
  have q (n : ℕ) : j + n - i = j - i + n := by omega
  rw [q]
  exact m.rents p b (j - i) a (fun _ ↦ 1) (by simp)
    (by simpa only [q, zpow_mul] using e) t

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model
