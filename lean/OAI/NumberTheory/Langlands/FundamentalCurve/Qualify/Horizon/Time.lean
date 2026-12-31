module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon.Probe
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HorizonPNT
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HorizonBin
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Time limit and inversion for period probing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon

open MeasureTheory.Langlands

open ArithmeticIntersections TimeGroup _root_.MeasureTheory Set
open Filter
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {f : TimeGroup G → ℝ}

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma rev_compact (h : HasCompactSupport f) :
    HasCompactSupport (fun z => f z⁻¹) :=
  h.comp_homeomorph (Homeomorph.inv _)

lemma rev_iff {ν : Nat.Primes → Measure G} :
    HorizonLaw ν ↔ ∀ f, Continuous f → HasCompactSupport f →
      Tendsto (rev ν f) atTop (𝓝 (∫ z, f z ∂kappa G)) := by
  constructor <;> intro h f hf hk
  · have l := h (fun z => f z⁻¹) (hf.comp continuous_inv) (rev_compact hk)
    rwa [integral_inv_eq_self] at l
  · have l := h (fun z => f z⁻¹) (hf.comp continuous_inv) (rev_compact hk)
    simpa only [rev, inv_inv, integral_inv_eq_self] using l

variable {R : Arith} {P : PrimePlaces R} {m : PrimeMotion P G}

private lemma slice (hf : Continuous f) (ν : Nat.Primes → Measure G)
    [∀ p, IsFiniteMeasure (ν p)] (p x) :
    Integrable (fun g => f (x, g)⁻¹) (ν p) :=
  (hf.comp (continuous_const.prodMk continuous_id).inv).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem hasTime [T2Space G] [PNT.PrimeTheorem] (v : m.Valid) :
    HasTimeLimit (rev m.measure) where
  add f g hf kf hg kg y := by
    apply HasSum.tsum_eq
    have s := (hasSum_horizonTerm (ν := m.measure) (rev_compact kf) y).add
      (hasSum_horizonTerm (ν := m.measure) (rev_compact kg) y)
    convert s using 1
    ext p
    simp only [Pi.add_apply, horizonTerm]
    rw [integral_add (slice hf m.measure p _) (slice hg m.measure p _), mul_add]
  smul f hf kf c y := by
    rw [rev, rev, horizonSum, horizonSum, ← tsum_mul_left]
    apply tsum_congr; intro p
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    ring
  mono f g hf kf hg kg le :=
    horizonSum_mono (ν := m.measure) (rev_compact kf) (rev_compact kg)
      (slice hf m.measure) (slice hg m.measure) (fun z => le _)
  timeLimit f hf kf := by
    classical
    let ν p := if p ∈ m.retained then haarProb G else (0 : Measure G)
    have fin (p) : IsFiniteMeasure (ν p) := by dsimp [ν]; split <;> infer_instance
    have hor : HorizonLaw ν := by
      apply (horizonLaw_haarProb G).congr_sparse (B := 1) (B' := 1) _ _ v.sparse
      · intro p hp
        exact (ite_eq_left (not_not.mp hp)).symm
      · simp
      · intro p
        dsimp [ν]; split <;> simp
    have same (p) : (m.measure p).real univ = (ν p).real univ := by
      dsimp [ν]
      by_cases hp : p ∈ m.retained
      · rw [m.measure_of_mem hp, ite_eq_left hp, m.law_eq_map p (v.measurable p).aemeasurable, Measure.real,
          Measure.map_apply (v.measurable p) MeasurableSet.univ]
        simp
      · rw [m.measure_of_notMem hp, ite_eq_right hp]
    let u := f ∘ (time : TimeGroup G → ℝ)
    have eq : rev m.measure u = rev ν u := by
      ext y
      apply tsum_congr; intro p
      simp only [u, Function.comp_apply, time, Prod.fst_inv, integral_const, same]
    have cu : Continuous u := hf.comp continuous_time
    have ku : HasCompactSupport u := compact_comp_time kf
    have int : (∫ z, u z ∂kappa G) = ∫ x, f x := by
      rw [kappa, integral_prod u (cu.integrable_of_hasCompactSupport ku)]
      simp [u, time]
      rfl
    rw [eq, ← int]
    exact rev_iff.mp hor u cu ku

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon
