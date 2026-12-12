module

public import OAI.NumberTheory.Transcendence.Deep.Gauss.PX
public import OAI.NumberTheory.Transcendence.Deep.RZ.Basic
public import OAI.NumberTheory.Transcendence.Arith.Local.Basic
import OAI.NumberTheory.Transcendence.Deep.RZ.Amalgamate

/-!
# RZ boundary points and probes

For the Gauss fields `D`, `C p` the two RZ discs consist of valuation
rings containing X (respectively 1/X). If a valuation in a disc
specializes to a point outside that disc and if p is a non-unit, that
valuation comes from a probe. Indeed X then has value one and its
residue is transcendental over the prime field; the valuation
on rational functions is the Gauss valuation. We prove this directly
by evaluating terms (without residue fields).

This lets us extend mod-p sections by zero from disc to whole space
when they vanish on probes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Polynomial

namespace RZ

section Rational

variable {F : Type*} [Field F] [CharZero F]
  {V : ValuationSubring F} {p : ℕ} [hp : Fact p.Prime]

open IsLocalRing

theorem rat_mem_iff (hpV : (p : F) ∈ V.nonunits) (a : ℚ) :
    algebraMap ℚ F a ∈ V ↔ ¬ p ∣ a.den := by
  have : CharP (ResidueField V) p := by
    rw [CharP.charP_iff_prime_eq_zero hp.1, ← map_natCast (residue V),
      residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]
    simpa
  rw [← CharP.cast_eq_zero_iff (ResidueField V) p,
    ← map_natCast (residue V), residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
    not_not, eq_ratCast, Rat.cast_def]
  have hd : (a.den : F) ≠ 0 := Nat.cast_ne_zero.mpr (by simp)
  constructor
  · intro h
    have hdvd : (a.den : V) ∣ a.num :=
      ⟨⟨_, h⟩, Subtype.ext (by simp [mul_div_cancel₀ _ hd])⟩
    have hc : IsCoprime (a.num : V) (a.den : V) := by
      simpa using a.isCoprime_num_den.map (Int.castRingHom V)
    exact hc.symm.isUnit_of_dvd hdvd
  · intro h
    obtain ⟨x, hx⟩ := (h.dvd : _ ∣ (a.num : V))
    have : (a.num : F) / (a.den : F) = x := by
      rw [div_eq_iff hd, mul_comm]
      simpa using congrArg (↑· : V → F) hx
    rw [this]
    exact x.property

theorem rat_equiv {E : Type*} [Field E] [CharZero E] {W : ValuationSubring E}
    (hpV : (p : F) ∈ V.nonunits) (hpW : (p : E) ∈ W.nonunits) :
    (V.valuation.comap (algebraMap ℚ F)).IsEquiv
      (W.valuation.comap (algebraMap ℚ E)) := by
  rw [Valuation.isEquiv_iff_val_le_one]
  intro a
  rw [Valuation.comap_apply, Valuation.comap_apply, V.valuation_le_one_iff,
    W.valuation_le_one_iff, rat_mem_iff hpV, rat_mem_iff hpW]

end Rational

section

variable {F : Type*} [Field F] {k : Type*} [Field k] [Algebra k F]
  {V W : ValuationSubring F}

/-- A coarsening at which x becomes a unit, with constants unchanged,
has the Gauss property. This form records a dominant coefficient. -/
theorem gauss_at_coarsening (h : V ≤ W)
    (he : (V.valuation.comap (algebraMap k F)).IsEquiv
      (W.valuation.comap (algebraMap k F)))
    {x : F} (hv : V.valuation x ≠ 1) (hw : W.valuation x = 1)
    (f : k[X]) :
    ∃ i, W.valuation (aeval x f) = W.valuation (algebraMap k F (f.coeff i)) ∧
      ∀ j, W.valuation (algebraMap k F (f.coeff j)) ≤ W.valuation (algebraMap k F (f.coeff i)) := by
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf], by simp [hf]⟩
  let t j := algebraMap k F (f.coeff j) * x ^ j
  have ht j : W.valuation (t j) = W.valuation (algebraMap k F (f.coeff j)) := by simp [t, hw]
  obtain ⟨i, hi, hm⟩ := Finset.exists_max_image f.support (fun j ↦ V.valuation (t j))
    (support_nonempty.mpr hf)
  have him : V.valuation (aeval x f) = V.valuation (t i) := by
    rw [aeval_def, eval₂_eq_sum, sum_def]
    refine V.valuation.map_sum_eq_of_lt (f := t) hi ?_
    intro j hj
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
    refine (hm j hj.1).lt_of_ne fun e ↦ hj.2 ?_
    have e' : W.valuation (t j) = W.valuation (t i) := congrArg (V.mapOfLE W h) e
    rw [ht, ht] at e'
    have e'' : V.valuation (algebraMap k F (f.coeff j)) =
        V.valuation (algebraMap k F (f.coeff i)) := he.eq_iff.mpr e'
    simp only [t, map_mul, map_pow, e''] at e
    have hn : V.valuation (algebraMap k F (f.coeff i)) ≠ 0 :=
      by simp [mem_support_iff.mp hi]
    have hx : 0 < V.valuation x := by
      have : x ≠ 0 := fun e ↦ by simp [e] at hw
      exact pos_iff_ne_zero.mpr (by simpa)
    rcases lt_or_gt_of_ne hv with hl|hl
    · exact (pow_right_strictAnti₀ hx hl).injective (mul_left_cancel₀ hn e)
    · exact (pow_right_strictMono₀ hl).injective (mul_left_cancel₀ hn e)
  refine ⟨i, ?_, fun j ↦ ?_⟩
  · rw [← ht]
    exact congrArg (V.mapOfLE W h) him
  · by_cases hj : f.coeff j = 0
    · simp [hj]
    rw [← ht, ← ht]
    obtain ⟨a, ha⟩ := (V.valuation_le_iff _ _).mp (hm j (mem_support_iff.mpr hj))
    exact (W.valuation_le_iff _ _).mpr ⟨⟨a, h a.property⟩, ha⟩

end
end RZ

namespace Deep.PX

open Arith.Local

variable {p : ℕ} [hp : Fact p.Prime]

def Probe.point (σ : Probe p) : RZ D := ⟨(integers (C p)).comap σ.toRingHom⟩

theorem Probe.mem_point (σ : Probe p) {x : D} : x ∈ σ.point.ring ↔ ‖σ x‖ ≤ 1 := Iff.rfl

def Probe.int (σ : Probe p) : σ.point.ring →+* integers (C p) :=
  RZ.valuationMap σ.toRingHom le_rfl

@[simp] theorem Probe.int_apply (σ : Probe p) (x) : (σ.int x : C p) = σ x := rfl

variable {V W : ValuationSubring D}

theorem val_rat_le_iff (hpW : (p : D) ∈ W.nonunits) (a b : ℚ) :
    W.valuation (algebraMap ℚ D a) ≤ W.valuation (algebraMap ℚ D b) ↔
    ‖algebraMap ℚ (C p) a‖ ≤ ‖algebraMap ℚ (C p) b‖ := by
  have h : (p : C p) ∈ (integers (C p)).nonunits := by
    simpa using ValuationSubring.coe_mem_nonunits_iff.mpr (p_mem_maximalIdeal p (C p))
  exact ((RZ.rat_equiv hpW h) a b).trans
    (NormedField.valuation.isEquiv_valuation_valuationSubring.symm _ _)

theorem dominant_at_boundary (hpW : (p : D) ∈ W.nonunits) (h : V ≤ W)
    (hv : V.valuation Xd ≠ 1) (hw : W.valuation Xd = 1) (f : ℚ[X]) :
    ∃ a : ℚ,
      W.valuation (aeval Xd f) = W.valuation (algebraMap ℚ D a) ∧
      ‖aeval (Xc p) f‖ = ‖algebraMap ℚ (C p) a‖ := by
  have hpV := ValuationSubring.nonunits_le_nonunits.mpr h hpW
  obtain ⟨i, hi, hm⟩ := RZ.gauss_at_coarsening h (RZ.rat_equiv hpV hpW) hv hw f
  exact ⟨_, hi, le_antisymm
    (((isGauss_Xc p).norm_eval_le_iff f).mpr (fun j ↦ (val_rat_le_iff hpW _ _).mp (hm j)))
    ((isGauss_Xc p).norm_coeff_le f i)⟩

theorem boundary_probe (hpW : (p : D) ∈ W.nonunits) (h : V ≤ W)
    (hv : V.valuation Xd ≠ 1) (hw : W.valuation Xd = 1) :
    ∃ σ : Probe p, σ.point.ring = W := by
  apply RZ.embed_algebraic (RatFunc ℚ)
  ext r
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, mem_integers,
    ← W.valuation_le_one_iff, ← r.num_div_denom]
  simp only [map_div₀, map_ratFunc_poly]
  change W.valuation (aeval Xd _) / W.valuation (aeval Xd _) ≤ 1 ↔
    ‖aeval (Xc p) _ / aeval (Xc p) _‖ ≤ 1
  have hd : aeval Xd r.denom ≠ 0 :=
    (map_ne_zero_iff _ (transcendental_iff_injective.mp transcendental_Xd)).mpr
      (RatFunc.denom_ne_zero r)
  have hc := (map_ne_zero_iff _
    (transcendental_iff_injective.mp (transcendental_Xc p))).mpr (RatFunc.denom_ne_zero r)
  obtain ⟨a, ha, ha'⟩ := dominant_at_boundary hpW h hv hw r.num
  obtain ⟨b, hb, hb'⟩ := dominant_at_boundary hpW h hv hw r.denom
  rw [norm_div, div_le_one (norm_pos_iff.mpr hc),
    div_le_one₀ (pos_iff_ne_zero.mpr (by simpa using hd)),
    ha, ha', hb, hb', val_rat_le_iff hpW]

/-- One of the two standard discs. -/
inductive Side
  | left
  | right
  deriving DecidableEq

namespace Side

def coord : Side → D
  | left => Xd
  | right => Xd⁻¹

def disc (d : Side) : Set (RZ D) := RZ.basic d.coord

variable (d : Side)

theorem isOpen_disc : IsOpen d.disc := RZ.isOpen_basic _

theorem mem_disc {x} : x ∈ d.disc ↔ d.coord ∈ x.ring := Iff.rfl

theorem cover (x : RZ D) : x ∈ left.disc ∨ x ∈ right.disc := x.ring.mem_or_inv_mem Xd

theorem transcendental_coord : Transcendental ℚ d.coord := by
  cases d
  · exact transcendental_Xd
  · intro h
    exact transcendental_Xd (by simpa [coord] using h.inv)

theorem coord_ne : d.coord ≠ 0 := by cases d <;> simp [coord]

theorem val_coord_one (V : ValuationSubring D) :
    V.valuation d.coord = 1 ↔ V.valuation Xd = 1 := by
  cases d <;> simp [coord]

@[simp] theorem probe_mem (σ : Probe p) : σ.point ∈ d.disc := by
  cases d <;> simp [mem_disc, Probe.mem_point, coord]

theorem probe_of_specializes {x y : RZ D} (hx : x ∈ d.disc) (hy : y ∉ d.disc) (h : x ⤳ y)
    (hp' : (p : D) ∈ x.ring.nonunits) : ∃ σ : Probe p, σ.point = x := by
  have hs := RZ.specializes_iff.mp h
  rw [mem_disc, ← ValuationSubring.valuation_le_one_iff] at hy
  have hv := (d.val_coord_one y.ring).not.mp (not_le.mp hy).ne'
  have hw : x.ring.valuation d.coord = 1 := by
    refine ((x.ring.valuation_le_one_iff _).mpr hx).eq_or_lt.resolve_right fun hlt ↦ ?_
    exact hy ((y.ring.mem_nonunits_iff.mp
      (ValuationSubring.nonunits_le_nonunits.mpr hs hlt)).le)
  obtain ⟨σ, hσ⟩ := boundary_probe hp' hs hv ((d.val_coord_one _).mp hw)
  exact ⟨σ, RZ.equiv.injective hσ⟩

end Side
end Deep.PX
end OAI.NumberTheory.Transcendence
