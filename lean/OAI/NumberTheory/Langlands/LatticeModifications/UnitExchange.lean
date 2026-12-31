module

public import OAI.NumberTheory.Langlands.LatticeModifications.Density

/-!
# Transfer between asymptotic units

Making explicit two consequences of using leading-term formulae in
place of exact MS formulae: the finite-multiple budget predicate on
arrays (even for scored nominal mass, vs literal zero-score mass) is
unchanged; and normalized length limits are literally the same.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter _root_.Topology

variable {I : Type*}

/-- Equivalence of units (ratio 1) and comparability of masses. -/
structure UnitExchange (F : Filter I) (unit mass unit' mass' : I → ℝ) : Prop where
  unit_pos : ∀ᶠ i in F, 0 < unit i
  mass_pos : ∀ᶠ i in F, 0 < mass i
  unit_ratio : Tendsto (fun i => unit' i / unit i) F (𝓝 1)
  mass_ratio : ∃ c > 0, Tendsto (fun i => mass' i / mass i) F (𝓝 c)

namespace UnitExchange

variable {F : Filter I} {u m v n : I → ℝ}

theorem symm (h : UnitExchange F u m v n) : UnitExchange F v n u m := by
  obtain ⟨pu,pm,t,c,pc,s⟩ := h
  constructor
  · filter_upwards [pu, t.eventually (lt_mem_nhds zero_lt_one)] with i p pos
    exact (div_pos_iff_of_pos_right p).mp pos
  · filter_upwards [pm, s.eventually (lt_mem_nhds pc)] with i p pos
    exact (div_pos_iff_of_pos_right p).mp pos
  · simpa only [inv_div, inv_one] using t.inv₀ one_ne_zero
  · exact ⟨_, inv_pos.mpr pc, by simpa only [inv_div] using s.inv₀ pc.ne'⟩

/-- Transfer a budget constant. -/
theorem budget (h : UnitExchange F u m v n) (K : ℝ) :
    ∃ K' : ℝ, ∀ᶠ i in F, ∀ x, x * m i ≤ K * u i → x * n i ≤ K' * v i := by
  obtain ⟨c, _, s⟩ := h.mass_ratio
  have b := (h.symm.unit_ratio.const_mul K).mul s
  rw [mul_one] at b
  refine ⟨K*c+1, ?_⟩
  filter_upwards [h.mass_pos, h.symm.mass_pos, h.symm.unit_pos,
    b.eventually (ge_mem_nhds (lt_add_one _))] with i pm pn pv hb x hx
  calc
    _ = x * m i * (n i / m i) := by field_simp
    _ ≤ K * u i * (n i / m i) :=
      mul_le_mul_of_nonneg_right hx (by positivity)
    _ = K * (u i / v i) * (n i / m i) * v i := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hb pv.le

private theorem transfer (h : UnitExchange F u m v n) {A : I → Prop} {x : I → ℝ}
    (a : ∃ K, ∀ᶠ i in F, A i ∧ x i * m i ≤ K * u i) :
    ∃ K, ∀ᶠ i in F, A i ∧ x i * n i ≤ K * v i := by
  obtain ⟨K,a⟩ := a
  obtain ⟨K',e⟩ := h.budget K
  exact ⟨K', (a.and e).mono fun _ ⟨⟨p,q⟩,r⟩ => ⟨p,r _ q⟩⟩

/-- Use $x=$ array cardinal, $A=$ tier condition. -/
theorem budget_iff (h : UnitExchange F u m v n) (A : I → Prop) (x : I → ℝ) :
    (∃ K, ∀ᶠ i in F, A i ∧ x i * m i ≤ K * u i) ↔
      ∃ K, ∀ᶠ i in F, A i ∧ x i * n i ≤ K * v i :=
  ⟨h.transfer, h.symm.transfer⟩

private theorem change_unit (h : UnitExchange F u m v n) {x : I → ℝ} {L : ℝ}
    (t : Tendsto (fun i => x i / u i) F (𝓝 L)) :
    Tendsto (fun i => x i / v i) F (𝓝 L) := by
  have q := t.mul h.symm.unit_ratio
  rw [mul_one] at q
  apply q.congr'
  filter_upwards [h.unit_pos] with i p
  rw [← mul_div_assoc, div_mul_cancel₀ _ p.ne']

/-- Use $x=$ unnormalized total length on the array
(or already divided by window size if appropriate). -/
theorem tendsto_iff (h : UnitExchange F u m v n) (x : I → ℝ) (L : ℝ) :
    Tendsto (fun i => x i / u i) F (𝓝 L) ↔ Tendsto (fun i => x i / v i) F (𝓝 L) :=
  ⟨h.change_unit, h.symm.change_unit⟩

end UnitExchange

namespace Station

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {r : Station I l y} {f : Filter I} {A : Badges}

/-- Input `hv`: e.g. `Festival.unit_spec` (`Festival/SpecClosure`).
Nominal budget here uses all leaves and the score factor on mass. -/
theorem exchange (hr : ∀ U : UFrame I, U.f ≤ f → r.Valid U A) (q : Gears) {v : I → ℝ}
    (hv : ∀ U : UFrame I, U.f ≤ f → Tendsto (fun i => v i / r.unit q A i) U.f (𝓝 1)) :
    UnitExchange f (r.unit q A) (fun i => r.mass A i * (r.s i).weight A)
      v (r.actualMass A) := by
  refine ⟨.of_forall (r.unit_pos q A), .of_forall fun _ => ?_, ?_, ?_⟩
  · positivity
  · exact (tendsto_iff_ultrafilter ..).mpr fun g => hv ⟨g⟩
  · refine ⟨1 / r.s0.weight A, by positivity, (tendsto_iff_ultrafilter ..).mpr fun g hg => ?_⟩
    let U : UFrame I := ⟨g⟩
    have h := hr U hg
    have t : Tendsto (fun i => (r.s i).weight A) U.f (𝓝 (r.s0.weight A)) :=
      (Real.continuous_exp.tendsto _).comp (tendsto_finsetSum A h.s.score).neg
    exact (h.actualMass.div t (r.s0.weight_pos A).ne').congr fun i => div_div _ _ _

end Station
end OAI.NumberTheory.Langlands.LatticeModifications
