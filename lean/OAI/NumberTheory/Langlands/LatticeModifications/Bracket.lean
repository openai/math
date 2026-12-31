module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.BracketDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Interior via neighbors
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData

variable {Leg C : Type} (c : ClockData Leg)

open Filter Topology
open scoped Classical

lemma len_neighbor {δ : ℚ} (hδ : 0 ≤ δ) (t j k) :
    c.len (c.neighbor t δ j) k = c.len t k * (1 + if j = k then (δ : ℝ) else 0) := by
  have : 0 < 1 + (δ : ℝ) := add_pos_of_pos_of_nonneg zero_lt_one (by exact_mod_cast hδ)
  simp only [len, neighbor, Real.exp_add]
  split
  · rw [Real.exp_log this]
  · rw [add_zero, Real.exp_zero]

lemma neighbor_shift (t δ j r) :
    c.neighbor (c.shift r t) δ j = c.shift r (c.neighbor t δ j) := by
  funext k; exact add_right_comm ..

lemma tendsto_neighbor (t j) : Tendsto (fun δ ↦ c.neighbor t δ j) (𝓝 0) (𝓝 t) := by
  apply tendsto_pi_nhds.2
  intro k
  unfold neighbor
  by_cases hj : j = k
  · simp only [ite_eq_left hj]
    have h := (tendsto_const_nhds (x := t k)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).add
        (Rat.continuous_coe_real.tendsto 0)).log (by norm_num))
    simpa only [Rat.cast_zero, add_zero, Real.log_one] using h
  · simp only [ite_eq_right hj, add_zero]
    exact tendsto_const_nhds

lemma exists_neighbor [Finite Leg] {P : c.Color → Prop} {t : c.Color} (h : ∀ᶠ u in 𝓝 t, P u) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ j, P (c.neighbor t δ j) := by
  have e : ∀ᶠ δ in 𝓝 0, ∀ j, P (c.neighbor t δ j) :=
    eventually_all.2 fun j ↦ (c.tendsto_neighbor _ j).eventually h
  have hp : ∀ᶠ δ : ℚ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  exact (hp.and (e.filter_mono nhdsWithin_le_nhds)).exists

variable {c} {f : C → c.Color} {s : Finset C} {t : c.Color}

lemma RatLen.neighbor (h : c.RatLen t) {δ : ℚ} (hδ : 0 ≤ δ) (j) :
    c.RatLen (c.neighbor t δ j) := by
  intro k
  obtain ⟨q, hq⟩ := h k
  exact ⟨q * (1 + if j = k then δ else 0), by
    simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_one, hq, len_neighbor c hδ]
    split
    · rfl
    · rw [Rat.cast_zero]⟩

lemma Bracket.extend {D : Type} {g : D → c.Color} {s' : Finset D} (h : c.Bracket f s t)
    (hfg : ∀ a ∈ s, ∃ b ∈ s', g b = f a) : c.Bracket g s' t := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun j ↦ ?_⟩
  obtain ⟨a, ha, e⟩ := h j
  obtain ⟨b, hb, r⟩ := hfg a ha
  exact ⟨b, hb, r.trans e⟩

lemma Bracket.shift (h : c.Bracket f s t) (r) :
    c.Bracket (fun a ↦ c.shift r (f a)) s (c.shift r t) := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun j ↦ ?_⟩
  obtain ⟨a, ha, e⟩ := h j
  exact ⟨a, ha, by simp only [e, neighbor_shift]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData

-- A little linear algebra, for both ℝ and ℚ.
namespace OAI.NumberTheory.Langlands.LatticeModifications.BracketAux

open Filter Topology
open scoped Classical

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K]

  {J C : Type} [Fintype J]

private lemma right (v : J → K) (hv : ∀ j, 0 < v j)
    (δ : K) (hδ : 0 < δ) :
    ∃ w : (J → K) → (J → K), Continuous w ∧ (∀ j, 0 < w v j) ∧
      ∀ y k, ∑ j, w y j * (v k * (1 + if j = k then δ else 0)) = y k := by
  let tot (y : J → K) := (∑ j, y j / v j) / (Fintype.card J + δ)
  refine ⟨fun y j ↦ (y j / v j - tot y) / δ, ?_, ?_, ?_⟩
  · unfold tot
    fun_prop
  · intro j
    apply div_pos _ hδ
    simp only [tot, div_self (hv j).ne']
    apply sub_pos.mpr
    have dp : 0 < (Fintype.card J : K) + δ := by positivity
    rw [div_lt_iff₀ dp]
    simp only [fun j ↦ div_self (hv j).ne', Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, one_mul]
    exact lt_add_of_pos_right _ hδ
  · intro y k
    have dp : 0 < (Fintype.card J : K) + δ := by positivity
    have ht : ∑ j, (y j / v j - tot y) / δ = tot y := by
      simp only [div_eq_mul_inv _ δ]
      rw [← Finset.sum_mul, ← div_eq_mul_inv, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, div_eq_iff hδ.ne', sub_eq_iff_eq_add]
      exact (eq_div_iff dp.ne').mp (show tot y = _ from rfl) |>.symm |>.trans (by ring)
    simp only [← mul_assoc, mul_add, mul_one, mul_ite, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul, ht]
    field_simp [(hv k).ne']
    ring

theorem lift (f : C → J → K) (s : Finset C) (v : J → K) (hv : ∀ j, 0 < v j)
    (δ : K) (hδ : 0 < δ)
    (h : ∀ j, ∃ a ∈ s, ∀ k, f a k = v k * (1 + if j = k then δ else 0)) :
    ∃ w : (J → K) → C → K, Continuous w ∧ (∀ a ∈ s, 0 < w v a) ∧
      (∀ y a, a ∉ s → w y a = 0) ∧ ∀ y k, ∑ a ∈ s, w y a * f a k = y k := by
  obtain ⟨w, cw, wv, wy⟩ := right v hv δ hδ
  choose b hb eb using h
  let d := ∑ a ∈ s, f a
  have e : ∀ᶠ ε in 𝓝 (0 : K), ∀ j, 0 < w (v - ε • d) j := by
    refine eventually_all.2 fun j ↦ ?_
    have c : Continuous fun ε : K ↦ w (v - ε • d) j := by fun_prop
    exact (isOpen_lt continuous_const c).mem_nhds (show 0 < w (v - (0 : K) • d) j from by
      rw [zero_smul, sub_zero]; exact wv j)
  have ep : ∀ᶠ ε in 𝓝[>] (0 : K), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hw⟩ := (ep.and (e.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨fun y a ↦ (if a ∈ s then ε else 0) +
      ∑ j, if b j = a then w (y - ε • d) j else 0, ?_, ?_, ?_, ?_⟩
  · refine continuous_pi fun a ↦ continuous_const.add ?_
    apply continuous_finsetSum
    intro j _
    by_cases hj : b j = a
    · simp only [ite_eq_left hj]; fun_prop
    · simp only [ite_eq_right hj]; exact continuous_const
  · intro a ha
    simp only [ite_eq_left ha]
    exact add_pos_of_pos_of_nonneg hε <|
      Finset.sum_nonneg (fun j _ ↦ ite_nonneg (hw j).le le_rfl)
  · intro y a ha
    have hne (j) : b j ≠ a := fun hj ↦ ha (hj ▸ hb j)
    simp only [ite_eq_right ha, zero_add, hne, ite_false, Finset.sum_const_zero]
  · intro y k
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul, zero_mul,
      Finset.sum_ite_mem, Finset.inter_self]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, hb, ite_true, eb, wy, d, Pi.sub_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, ← Finset.mul_sum]
    abel

end OAI.NumberTheory.Langlands.LatticeModifications.BracketAux

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData

open Filter Topology
open scoped Classical

variable {Leg C : Type} [Finite Leg] {c : ClockData Leg}
  {f : C → c.Color} {s : Finset C} {t : c.Color}

/-- A continuous choice of lifts through the polarization map,
strictly positive on the shape at the requested nominal point. -/
theorem Bracket.continuous_lift (h : c.Bracket f s t) :
    ∃ w : c.Color → C → ℝ, Continuous w ∧ (∀ a ∈ s, 0 < w (c.len t) a) ∧
      (∀ y a, a ∉ s → w y a = 0) ∧
      ∀ y k, ∑ a ∈ s, w y a * c.len (f a) k = y k := by
  obtain ⟨δ, hδ, hj⟩ := h
  let := Fintype.ofFinite Leg
  refine BracketAux.lift _ s (c.len t) (c.len_pos t) δ (by exact_mod_cast hδ) (fun j ↦ ?_)
  obtain ⟨a, ha, e⟩ := hj j
  refine ⟨a, ha, fun k ↦ ?_⟩
  rw [e, c.len_neighbor hδ.le]; split <;> rfl

theorem Bracket.interior (h : c.Bracket f s t) :
    ∀ᶠ y in 𝓝 (c.len t), ∃ w : C → ℝ, (∀ a ∈ s, 0 < w a) ∧ (∀ a ∉ s, w a = 0) ∧
      ∀ k, ∑ a ∈ s, w a * c.len (f a) k = y k := by
  obtain ⟨w, cw, wv, ws, wy⟩ := h.continuous_lift
  have hp : ∀ᶠ y in 𝓝 (c.len t), ∀ a ∈ s, 0 < w y a := by
    rw [eventually_all_finset]
    intro a ha
    exact (isOpen_lt continuous_const ((continuous_apply a).comp cw)).mem_nhds (wv a ha)
  filter_upwards [hp] with y hy
  exact ⟨w y, hy, ws y, wy y⟩

theorem Bracket.lift_rat (h : c.Bracket f s t) (ht : c.RatLen t)
    (hf : ∀ a ∈ s, c.RatLen (f a)) :
    ∃ w : C → ℚ, (∀ a ∈ s, 0 < w a) ∧ (∀ a ∉ s, w a = 0) ∧
      ∀ k, ∑ a ∈ s, (w a : ℝ) * c.len (f a) k = c.len t k := by
  obtain ⟨δ, hδ, hj⟩ := h
  choose v ev using ht
  have hf' (a j) : ∃ q : ℚ, a ∈ s → (q : ℝ) = c.len (f a) j := by
    by_cases ha : a ∈ s
    · obtain ⟨q, eq⟩ := hf a ha j
      exact ⟨q, fun _ ↦ eq⟩
    · exact ⟨0, fun h ↦ False.elim (ha h)⟩
  choose cols ec using hf'
  have vp (j) : 0 < v j := by
    have : 0 < (v j : ℝ) := by rw [ev]; exact c.len_pos ..
    exact_mod_cast this
  let := Fintype.ofFinite Leg
  obtain ⟨w, _, wv, ws, wy⟩ := BracketAux.lift cols s v vp δ hδ <| by
    intro j
    obtain ⟨a, ha, e⟩ := hj j
    refine ⟨a, ha, fun k ↦ Rat.cast_injective (α := ℝ) ?_⟩
    rw [ec _ _ ha, Rat.cast_mul, Rat.cast_add, Rat.cast_one, ev, e, len_neighbor _ hδ.le]
    split
    · rfl
    · rw [Rat.cast_zero]
  refine ⟨w v, wv, ws v, fun k ↦ ?_⟩
  rw [← ev, ← wy v k, Rat.cast_sum]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [Rat.cast_mul, ec _ _ ha]

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
