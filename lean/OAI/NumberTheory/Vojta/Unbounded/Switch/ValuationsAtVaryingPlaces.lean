module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import OAI.NumberTheory.Vojta.Geometry.Ultrafield.Basic
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
import OAI.NumberTheory.Vojta.Geometry.Height.Center
import OAI.NumberTheory.Transcendence.Arith.Place.Value

noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts

variable {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {K : Type} [Field K] [Algebra ℚ K]
  (φ : K →+* Ultrafield u F)
  (l : Ultrafilter (Σ i, Place (F i))) (hl : Tendsto Sigma.fst l.toFilter u.toFilter)

include hl

private lemma exists_ring :
    ∃ O : ValuationSubring K, (∀ q, algebraMap ℚ K q ∈ O) ∧
      ∀ x : K, ∀ b : ∀ i, F i, Ultrafield.mk b = φ x →
        (x ∈ O ↔ ∃ C : PlaceBound,
          ∀ᶠ z in l.toFilter, z.2.abv (b z.1) ≤ Real.exp (C z.2.base)) := by
  let g := (Ultrafield.reindex Sigma.fst hl).comp φ
  refine ⟨(centerRing l Sigma.snd).comap g, fun q => ?_, fun x b hb => ?_⟩
  · rw [ValuationSubring.mem_comap, g.map_rat_algebraMap,
      ← (Ultrafield.mk (u := l)).map_rat_algebraMap, mk_mem_centerRing]
    obtain ⟨C, hC⟩ := exists_abv_placeBound q
    exact ⟨C, Eventually.of_forall fun z => by
      simpa using hC (z.2.comap (algebraMap ℚ _))⟩
  · rw [ValuationSubring.mem_comap, RingHom.comp_apply, ← hb, Ultrafield.reindex_mk,
      mk_mem_centerRing]

/-- Adèlic comparison criterion for an ultrafilter of places. -/
public lemma exists_spot :
    ∃ O : ValuationSubring K, (∀ q, algebraMap ℚ K q ∈ O) ∧
      ∀ {x y : K} {a b : ∀ i, F i}, Ultrafield.mk a = φ x → Ultrafield.mk b = φ y →
        (O.valuation x ≤ O.valuation y ↔ ∃ C : Option Nat.Primes →₀ ℝ,
          ∀ᶠ z in l.toFilter, z.2.abv (a z.1) ≤ Real.exp (C z.2.base) * z.2.abv (b z.1)) := by
  obtain ⟨O, hQ, h⟩ := exists_ring φ l hl
  refine ⟨O, hQ, fun {x y a b} ha hb => ?_⟩
  by_cases hy : y = 0
  · subst y
    rw [map_zero, Ultrafield.mk_eq_zero] at hb
    refine ⟨fun hx => ⟨0, ?_⟩, ?_⟩
    · have : x = 0 := by simpa using hx
      rw [this, map_zero, Ultrafield.mk_eq_zero] at ha
      filter_upwards [hl.eventually ha, hl.eventually hb] with z hz hz'
      rw [hz, hz']
      simp
    · rintro ⟨C, hC⟩
      by_contra! hx
      have hx' : x ≠ 0 := ne_of_apply_ne _ hx.ne'
      have hn : Ultrafield.mk (u := u) a ≠ 0 := by rwa [ha, map_ne_zero]
      obtain ⟨z, hz, hz', hz''⟩ := (hC.and ((hl.eventually hb).and
        (hl.eventually (Ultrafield.mk_ne_zero.mp hn)))).exists
      rw [hz', map_zero, mul_zero] at hz
      exact (z.2.abv.pos hz'').not_ge hz
  have hn : Ultrafield.mk (u := u) b ≠ 0 := by rwa [hb, map_ne_zero]
  rw [← div_le_one₀ (show 0 < O.valuation y from
    pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hy)),
    ← map_div₀, O.valuation_le_one_iff, h _ (a / b) (by rw [Ultrafield.mk_div, ha, hb, map_div₀])]
  refine exists_congr fun _ => eventually_congr ?_
  filter_upwards [hl.eventually (Ultrafield.mk_ne_zero.mp hn)] with z hz
  rw [Pi.div_apply, map_div₀, div_le_iff₀ (z.2.abv.pos hz)]

omit hl in
/-- A local error supported on finitely many rational places eventually
vanishes for an ultrafilter of places escaping each base. -/
public lemma eventually_bound_zero (he : ∀ p, ∀ᶠ z in l.toFilter, z.2.base ≠ p)
    (C : Option Nat.Primes →₀ ℝ) :
    ∀ᶠ z in l.toFilter, C z.2.base = 0 := by
  filter_upwards [C.support.eventually_all.mpr fun p _ => he p] with z hz
  exact Finsupp.notMem_support_iff.mp (fun h => hz _ h rfl)

end OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts
