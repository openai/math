module
import OAI.NumberTheory.Langlands.PrimeBasic

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Cell
public import OAI.NumberTheory.Langlands.Profile.Cell.CellOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Geometry and return of cells
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open ArithmeticIntersections Arith TimeGroup
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {A : R.Bundle}

open Filter Topology

namespace Cell

variable (m : PrimeMotion P G) (γ : ReturnGerm P) (z : TimeGroup G)

abbrev shift (i : PIndex P) := (m.alpha i.2.1 i.2.2)⁻¹

omit [MeasurableSpace G] [BorelSpace G] in
theorem near {U : Set (TimeGroup G)} (h : U ∈ 𝓝 (1 : TimeGroup G)) :
    ∃ S ∈ 𝓝 z, ∀ᶠ i in γ.filter, ∀ y ∈ S,
      y * shift m i * (target m γ z i.1)⁻¹ ∈ U := by
  let θ := γ.theta m.sample
  let F : TimeGroup G × TimeGroup G → TimeGroup G :=
    fun y => y.1 * y.2⁻¹ * (z * θ⁻¹)⁻¹
  have a : F (z,θ) = 1 := mul_inv_cancel _
  have fc : Continuous F := by unfold F; fun_prop
  obtain ⟨S,hs,T,ht,st⟩ := mem_nhds_prod_iff.mp
    (fc.continuousAt (x := (z,θ)) (show U ∈ 𝓝 (F (z,θ)) by rwa [a]))
  refine ⟨S,hs,?_⟩
  filter_upwards [(γ.tendsto_theta m.sample) ht] with i hi y hy
  have e : shift m i = (m.sample.theta i)⁻¹ * tauBack i.1 := by
    apply Prod.ext
    · change Multiplicative.ofAdd (-logPrime i.2.1) =
        Multiplicative.ofAdd (-(logPrime i.2.1 - i.1) + -i.1)
      congr 1
      ring
    · exact (mul_one _).symm
  rw [e, target, mul_inv_rev, ← mul_assoc y, mul_assoc, mul_inv_cancel_left]
  exact st (a := (y, m.sample.theta i)) ⟨hy,hi⟩

omit [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] in
private theorem lower_band {I : FBand L} {z : TimeGroup G}
    (hz : z.1.toAdd ∈ I.region) : I.lower ≤ Real.exp z.1.toAdd :=
  Real.exp_le_exp.mpr hz.1.le

omit [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] in
private theorem inside_shift {e : LowBox L} {y}
    (hy : (y : TimeGroup G).1.toAdd ∈ e.B.band.region) (i : PIndex P) :
    (y * shift m i).1.toAdd ∈ (e.C i.2.1).band.region :=
  ⟨add_lt_add_left hy.1 _,add_le_add_left hy.2 _⟩

omit [CompactSpace G] in
private theorem aligns {e : LowBox L} {V : Profile.Cell G}
    (inside : Inside V e.B) (i : PIndex P) :
    Aligned i.2.1 (shift m i) (0 - depthLo i.2.1 e.d) (V.layer e.B.age)
      ((V.layer e.h).right (shift m i)) := by
  intro y
  rw [Profile.right_apply, mul_inv_cancel_right]
  intro hy
  have mem : y ∈ V := V.support_layer _ hy.ne'
  have band := inside y mem
  have cross := (e.cross i.2.1).bound
  rw [V.layer_mem' mem e.B.pos.le, V.layer_mem' mem e.pos.le, aperture, ← mul_assoc]
  apply le_trans cross
  exact mul_le_mul_of_nonneg_left
    (min_le_min (lower_band band) (lower_band (inside_shift m band i)))
    (mul_nonneg (sub_nonneg.mpr e.lt.le) (logPrime_pos _).le)

variable {U : Set (TimeGroup G)} {c : ℝ}

def ofInside {e : LowBox L} {V : Profile.Cell G} (inside : Inside V e.B) (le : e.h ≤ c)
    (near : ∀ᶠ i in γ.filter, ∀ y ∈ V, y * shift m i * (target m γ z i.1)⁻¹ ∈ U) :
    Cell m γ e z U c where
  high := V.layer e.B.age
  low i := (V.layer e.h).right (shift m i)
  mass := V.size * e.h
  mass_nn := mul_nonneg (by unfold Profile.Cell.size; positivity) e.pos.le
  high_fit := Profile.Cell.layer_le.mpr fun y hy => by
    rw [Box.profile_apply, ite_eq_left (inside y hy)]
  low_fit i y := by
    rw [Profile.right_apply]
    by_cases h : y * (shift m i)⁻¹ ∈ V
    · have mem := inside_shift m (inside _ h) i
      rw [inv_mul_cancel_right] at mem
      rw [Box.profile_apply, ite_eq_left mem]
      exact V.layer_apply_le e.pos.le _
    · rw [Profile.Cell.layer_notMem h]
      exact Profile.nonneg_apply ..
  low_mass i := by rw [Profile.mass_right,V.mass_layer e.pos.le]
  align := by exact aligns m inside
  thin := by
    filter_upwards [near] with i hi
    refine ⟨?_,fun _ => (V.layer_apply_le e.pos.le _).trans le⟩
    intro y hy
    have h := hi (y * (shift m i)⁻¹) (V.support_layer e.h hy)
    rwa [inv_mul_cancel_right] at h

end Cell

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
