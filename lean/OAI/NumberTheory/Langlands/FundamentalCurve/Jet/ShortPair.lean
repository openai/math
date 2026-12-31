module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Cadence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Thin pairs crossing between pitches
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open MeasureTheory.Langlands

open ArithmeticIntersections Filter Topology TimeGroup _root_.MeasureTheory Set

variable {L : ℝ}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Thin bars at two points separated by j pitches. -/
theorem short_pair (hL : 0 < L) (p : Nat.Primes) (j : ℤ) (g : G)
    {z z' : TimeGroup G} (eq : z' = z * pitch p g ^ j)
    {U : Set (TimeGroup G)} (hu : U ∈ 𝓝 1) {k : ℝ} (hk : 0 < k) :
    ∃ (A B : Box L) (a b : Set G) (ha : MeasurableSet a) (hb : MeasurableSet b),
      (∀ d, 0 ≤ d → d ≤ (k/2) * logPrime p * min (scale z) (scale z') →
        Cross p j A B (-d) 0) ∧
      a = (· * g ^ j) ⁻¹' b ∧
      (A.bar ha).Thin U k z ∧ (B.bar hb).Thin U k z' ∧
      0 < (B.bar hb).mass ∧ (A.bar ha).mass = 2 * (B.bar hb).mass := by
  classical
  rw [nhds_prod_eq] at hu
  obtain ⟨V,v,W,w,sub⟩ := mem_prod_iff.mp hu
  obtain ⟨W',sub',o,h1⟩ := mem_nhds_iff.mp w
  let N (x : ℝ) := {y : ℝ | Multiplicative.ofAdd (y - x) ∈ V}
  have n (x) : N x ∈ 𝓝 x := by
    exact
      ((continuous_id'.sub continuous_const).tendsto x)
        (show {y : ℝ | Multiplicative.ofAdd y ∈ V} ∈ 𝓝 (x-x) by rw [sub_self]; exact v)
  have time : z'.1.toAdd = z.1.toAdd + j * logPrime p := by
    rw [eq]
    simp [pitch, zsmul_eq_mul]
  obtain ⟨A,B,va,vb,ka,kb,m,cross⟩ :=
    Cadence.bands hL p j (half_pos hk) time (n _) (n _)
  let M (z : TimeGroup G) := (· * z.2⁻¹) ⁻¹' W'
  have hm (z) : MeasurableSet (M z) :=
    o.measurableSet.preimage (continuous_id.mul continuous_const).measurable
  have thin (C : Box L) (z : TimeGroup G) (vc : Cadence.Closed C ⊆ N z.1.toAdd) (kc : C.age ≤ k) :
      (C.bar (hm z)).Thin U k z := by
    constructor
    · intro y hy
      rw [Function.mem_support,Box.bar_apply] at hy
      split at hy
      next h => exact sub ⟨vc ⟨h.1.1.le,h.1.2⟩,sub' h.2⟩
      · contradiction
    · intro y
      rw [Box.bar_apply]
      split
      · exact kc
      · exact hk.le
  have mass (z) : (haarProb G).real (M z) = (haarProb G).real W' :=
    congrArg ENNReal.toReal (measure_preimage_mul_right (haarProb G) z.2⁻¹ W')
  refine ⟨A,B,_,_,hm z,hm z',cross,?_,
    thin A z va (by linarith), thin B z' vb (by linarith),?_,?_⟩
  · rw [eq]
    ext
    simp [M,pitch,mul_assoc]
  · rw [Box.mass_bar,mass]
    exact mul_pos B.mass_pos (ENNReal.toReal_pos (o.measure_pos (haarProb G) ⟨_,h1⟩).ne'
      (measure_ne_top _ _))
  · rw [Box.mass_bar,Box.mass_bar,mass,mass,m,mul_assoc]

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
