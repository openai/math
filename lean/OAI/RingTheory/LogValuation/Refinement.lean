module

public import OAI.RingTheory.LogValuation.ToricBasis
public import OAI.RingTheory.LogValuation.Residue
public import OAI.RingTheory.ValueField.Scale

/-!
# Refinement by a residue valuation

Let `v` take values modulo `o(R)`, and let `m` be its coarsening modulo `O(R)`.
The values of `v` on units for `m`, measured in units of `R`, induce a real
logarithmic valuation on the residue field of `m`.

Conversely, given a toric basis, we lift a residue valuation while keeping the
values of `v` on Laurent monomials. This determines the refinement everywhere
since the monomials and the units generate the multiplicative group.
-/

public section

namespace OAI.RingTheory.LogValuation

section

variable {K ι : Type*} [Field K]

/-- `v` refines `m` with residual valuation `w` at scale `R`. -/
structure Refines (v m : LogValuation K ValueField) (R : ValueField)
    (w : LogValuation m.Residue ℝ) : Prop where
  scale_pos : 0 < R
  lt_of_coarse_lt : ∀ {x y : K}, m x < m y → v x < v y
  value_eq : ∀ {x : K}, m x = 0 → v.value x = w.value (m.residue x) • R

end

-- For a multiplicative norm, the ultrametric inequality follows once two
-- elements of strictly negative log norm cannot sum to one.
private theorem exists_of_additive_value {K Δ : Type*} [Field K] [AddCommGroup Δ] [LinearOrder Δ]
    [IsOrderedAddMonoid Δ] (s : K → Δ)
    (hmul : ∀ {x y}, x ≠ 0 → y ≠ 0 → s (x * y) = s x + s y)
    (hneg : ∀ {x y}, x ≠ 0 → y ≠ 0 → s x < 0 → s y < 0 → x + y = 1 → False) :
    ∃ v : LogValuation K Δ, ∀ x, x ≠ 0 → v.value x = s x := by
  classical
  let f (x : K) : WithBot Δ := if x = 0 then ⊥ else ↑(s x)
  suffices h : ∃ v : LogValuation K Δ, ⇑v = f by
    obtain ⟨v, hv⟩ := h
    exact ⟨v, fun x hx => v.value_eq (by simp [hv, f, hx])⟩
  refine ⟨⟨f, by simp [f], ?_, ?_, ?_⟩, rfl⟩
  · have h := hmul one_ne_zero one_ne_zero
    have h' : s 1 = 0 := by simpa using h.symm
    simp [f, h']
  · intro x y
    by_cases hx : x = 0
    · simp [f, hx]
    by_cases hy : y = 0
    · simp [f, hy]
    simp [f, hx, hy, hmul hx hy]
  · intro x y
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    by_cases hz : x + y = 0
    · simp [f, hz]
    simp only [f, ite_eq_right hx, ite_eq_right hy, ite_eq_right hz, le_max_iff, WithBot.coe_le_coe]
    by_contra! h
    have neg {a z} (ha : a ≠ 0) (hz : z ≠ 0) (h : s a < s z) : s (a / z) < 0 := by
      have e := hmul (div_ne_zero ha hz) hz
      rw [div_mul_cancel₀ _ hz] at e
      exact (add_lt_add_iff_right (s z)).mp (by rw [← e, zero_add]; exact h)
    exact hneg (div_ne_zero hx hz) (div_ne_zero hy hz)
      (neg hx hz h.1) (neg hy hz h.2) (by rw [← add_div, div_self hz])

variable {K : Type*} [Field K] {m v : LogValuation K ValueField} {R : ValueField}

private theorem lt_of_aboveScale_lt (hbig : ∀ x, ValueField.aboveScale R (v.value x) = m.value x) :
    ∀ {x y}, m x < m y → v x < v y := by
  have eq (x) : WithBot.map (ValueField.aboveScale R) (v x) = m x := by
    by_cases hx : x = 0
    · simp [hx]
    rw [m.eq_value hx, v.eq_value hx, WithBot.map_coe, hbig]
  intro x y h
  exact (ValueField.aboveScale_mono R).withBot_map.reflect_lt (by rwa [eq, eq])

/-- `v` induces a residual valuation at scale `R`. -/
theorem exists_residue_valuation (hR : 0 < R)
    (hbig : ∀ x, ValueField.aboveScale R (v.value x) = m.value x)
    (hsmall : ∀ x, ValueField.atScale R (v.value x) = v.value x) :
    ∃ w, v.Refines m R w := by
  -- Read `v` on arbitrary representatives, dividing by the scale.
  choose f hf using m.residue_surjective
  let s (y : m.Residue) := ValueField.scaleCoefficient R (v.value (f y))
  have s_eq {x} (hx : m x = 0) : s (m.residue x) = ValueField.scaleCoefficient R (v.value x) := by
    have hm : m (f (m.residue x)) = 0 := by
      rw [← m.residue_ne_zero_iff, hf]
      exact m.residue_ne_zero_iff.mpr hx
    unfold s
    apply congrArg
    refine LogValuation.value_eq_of_eq (v.map_eq_of_sub_lt (lt_of_aboveScale_lt hbig ?_))
    rw [hx]
    exact (m.residue_eq_iff hm.le hx.le).mp (hf _)
  have eq {x} (hx : m x = 0) : v.value x = s (m.residue x) • R := by
    rw [s_eq hx]
    exact (hsmall x).symm.trans (by
      rw [ValueField.atScale_apply, hbig, show m.value x = 0 from m.value_eq hx, zero_add])

  have mul : ∀ {a b}, a ≠ 0 → b ≠ 0 → s (a * b) = s a + s b := by
    intro a b ha hb
    obtain ⟨x, hx, rfl⟩ := m.exists_residue_ne ha
    obtain ⟨y, hy, rfl⟩ := m.exists_residue_ne hb
    have hxy : m (x * y) = 0 := by rw [m.map_mul, hx, hy, add_zero]
    rw [← m.residue_mul hx.le hy.le, s_eq hxy,
      v.value_mul (m.ne_zero_of_apply_eq_zero hx) (m.ne_zero_of_apply_eq_zero hy),
      s_eq hx, s_eq hy, map_add]
  have neg : ∀ {a b}, a ≠ 0 → b ≠ 0 → s a < 0 → s b < 0 → a + b = 1 → False := by
    have aux {x} (hx : m x = 0) (h : s (m.residue x) < 0) : v x < 0 := by
      rw [v.eq_value (m.ne_zero_of_apply_eq_zero hx), eq hx]
      exact WithBot.coe_lt_coe.mpr (smul_neg_of_neg_of_pos h hR)
    intro a b ha hb ha' hb' h
    obtain ⟨x, hx, rfl⟩ := m.exists_residue_ne ha
    obtain ⟨y, hy, rfl⟩ := m.exists_residue_ne hb
    have e : v (x + y) = v 1 := by
      apply v.map_eq_of_sub_lt
      apply lt_of_aboveScale_lt hbig
      rw [m.map_one, ← m.residue_eq_iff (m.map_add_le hx.le hy.le) m.map_one.le,
        m.residue_add hx.le hy.le, h, m.residue_one]
    exact (v.map_add_lt (aux hx ha') (aux hy hb')).ne (e.trans v.map_one)

  obtain ⟨w, hw⟩ := exists_of_additive_value s mul neg
  refine ⟨w, hR, lt_of_aboveScale_lt hbig, fun {x} hx => ?_⟩
  rw [hw _ (m.residue_ne_zero_iff.mpr hx)]
  exact eq hx

/-- Lift a residual valuation, keeping prescribed values of toric monomials. -/
theorem ToricBasis.exists_refinement {ι : Type*} [Fintype ι] {t : ι → K}
    (T : ToricBasis m t) (hR : 0 < R)
    (hbig : ∀ x, ValueField.aboveScale R (v.value x) = m.value x)
    (hsmall : ∀ x, ValueField.atScale R (v.value x) = v.value x)
    (w : LogValuation m.Residue ℝ) :
    ∃ g : LogValuation K ValueField, g.Refines m R w ∧
      (∀ x, ValueField.aboveScale R (g.value x) = m.value x) ∧
      (∀ x, ValueField.atScale R (g.value x) = g.value x) ∧
      ∀ x, v (T.monomial x) = g (T.monomial x) := by
  -- The only possible values: normalize by the marking monomial, then
  -- take residue and use `w` there.
  let s (x : K) :=
    v.value (T.monomial x) + w.value (m.residue (x / T.monomial x)) • R
  have s_eq {x} (hx : m x = 0) : s x = w.value (m.residue x) • R := by
    simp [s, T.monomial_of_val hx]
  have big (x) : ValueField.aboveScale R (s x) = m.value x := by
    simp [s, hbig, T.value_monomial]

  have mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → s (x * y) = s x + s y := by
    intro x y hx hy
    have hX := T.val_div_monomial hx
    have hY := T.val_div_monomial hy
    unfold s
    rw [T.monomial_mul hx hy, v.value_mul (T.monomial_ne_zero _) (T.monomial_ne_zero _),
      mul_div_mul_comm, m.residue_mul hX.le hY.le,
      w.value_mul (m.residue_ne_zero_iff.mpr hX) (m.residue_ne_zero_iff.mpr hY),
      add_smul, add_add_add_comm]
  have neg : ∀ {x y}, x ≠ 0 → y ≠ 0 → s x < 0 → s y < 0 → x + y = 1 → False := by
    have aux {x} (h : s x < 0) : m x ≤ 0 ∧ w (m.residue x) < 0 := by
      have h' := ValueField.aboveScale_mono R h.le
      rw [big, map_zero, m.value_nonpos_iff] at h'
      refine ⟨h', ?_⟩
      rcases h'.lt_or_eq with hx | hx
      · simp [m.residue_of_lt hx]
      · rw [s_eq hx] at h
        rw [w.eq_value (m.residue_ne_zero_iff.mpr hx)]
        apply WithBot.coe_lt_coe.mpr
        exact lt_of_not_ge fun hp => h.not_ge (smul_nonneg hp hR.le)
    intro x y _ _ hx hy h
    obtain ⟨hxm, hxw⟩ := aux hx
    obtain ⟨hym, hyw⟩ := aux hy
    exact (w.map_add_lt hxw hyw).ne (by
      rw [← m.residue_add hxm hym, h, m.residue_one, w.map_one])

  obtain ⟨g, hg⟩ := exists_of_additive_value s mul neg
  have geq (x) : g.value x = s x := by
    by_cases hx : x = 0
    · simp [hx, s, T.monomial_zero]
    exact hg _ hx
  have gbig (x) : ValueField.aboveScale R (g.value x) = m.value x := by rw [geq, big]
  refine ⟨g, ⟨hR, lt_of_aboveScale_lt gbig, ?_⟩, gbig, ?_, ?_⟩
  · intro x hx
    rw [geq, s_eq hx]
  · intro x
    simp [geq, s, hsmall]
  · intro x
    apply (v.value_eq_value_iff g _).mp
    simp [geq, s, T.monomial_monomial, T.monomial_ne_zero]

/-- Transfer triviality on a coefficient field through the refinement relation. -/
theorem Refines.trivial_iff {w : LogValuation m.Residue ℝ} (h : v.Refines m R w)
    (k : Type*) [Field k] [Algebra k K] [m.Trivial k] :
    v.Trivial k ↔ w.Trivial k := by
  have iff {c : k} (hc : c ≠ 0) :
      v (algebraMap k K c) = 0 ↔ w (algebraMap k m.Residue c) = 0 := by
    rw [v.eq_value ((map_ne_zero _).mpr hc), w.eq_value ((map_ne_zero _).mpr hc),
      h.value_eq (m.trivial hc), m.residue_algebraMap]
    simp [smul_eq_zero, h.scale_pos.ne']
  exact ⟨fun _ => ⟨fun _ hc => (iff hc).mp (v.trivial hc)⟩,
    fun _ => ⟨fun _ hc => (iff hc).mpr (w.trivial hc)⟩⟩

/-- Compare values of units in a refinement. -/
theorem Refines.le_add_iff_residue_le_add {w : LogValuation m.Residue ℝ}
    (H : v.Refines m R w) {f g : K}
    (hf : m f = 0) (hg : m g = 0) (C : ℝ) :
    v f ≤ v g + ↑(C • R) ↔ w (m.residue f) ≤ w (m.residue g) + ↑C := by
  rw [v.eq_value (m.ne_zero_of_apply_eq_zero hf), v.eq_value (m.ne_zero_of_apply_eq_zero hg),
    H.value_eq hf, H.value_eq hg,
    w.eq_value (m.residue_ne_zero_iff.mpr hf), w.eq_value (m.residue_ne_zero_iff.mpr hg),
    ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe, WithBot.coe_le_coe,
    ← add_smul, smul_le_smul_iff_of_pos_right H.scale_pos]

/-- A bound with margin `c` at scale `R` can be checked on residues when
the right-hand side is a unit for the coarsening. -/
theorem Refines.add_le_iff_residue_add_le {w : LogValuation m.Residue ℝ}
    (hv : v.Refines m R w) (big : v.map (ValueField.aboveScale R) = m)
    {a b : K} (ha : m a ≤ 0) (hb : m b = 0) (c : ℝ) :
    v a + ↑(c • R) ≤ v b ↔ w (m.residue a) + c ≤ w (m.residue b) := by
  rcases ha.lt_or_eq with h | h
  · refine iff_of_true ?_ (by simp [m.residue_of_lt h])
    refine ((ValueField.aboveScale_mono R).withBot_map.reflect_lt ?_).le
    rw [WithBot.map_add, WithBot.map_coe, ValueField.aboveScale_smul, ValueField.aboveScale_self,
      smul_zero, WithBot.coe_zero, add_zero, ← LogValuation.map_apply,
      ← LogValuation.map_apply, big, hb]
    exact h
  · rw [v.eq_value (m.ne_zero_of_apply_eq_zero h), v.eq_value (m.ne_zero_of_apply_eq_zero hb),
      hv.value_eq h, hv.value_eq hb, ← WithBot.coe_add,
      WithBot.coe_le_coe, ← add_smul, smul_le_smul_iff_of_pos_right hv.scale_pos,
      w.eq_value (m.residue_ne_zero_iff.mpr h), w.eq_value (m.residue_ne_zero_iff.mpr hb),
      ← WithBot.coe_add, WithBot.coe_le_coe]

end OAI.RingTheory.LogValuation
