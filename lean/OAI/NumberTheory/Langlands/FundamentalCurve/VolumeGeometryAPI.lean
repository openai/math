module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Integral
public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Mask
public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Valid.EnergyLimit

/-!
# Interface between waves and volume geometry

For a tape and a mode we use a cone W of profiles (pure waves)
satisfying the geometric conditions of `ExactWaves`, and a parabola
formula for degree of kernel cuts above the critical mass.
These data (`VTape.Wave`) follow from affine height and the limiting
spectral energy condition `ExactEnergy`.

`VolumeGeometry` packages the main geometric input for integrated volume
and variation; `MaskGeometry` a complementary input for variation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections MatrixVolume _root_.MeasureTheory Filter Topology
open scoped Ac Analysis.Langlands.Frobenius ENNReal

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

namespace VTape

/-- Affine height on the positive-rank range, with given spectral measures. -/
abbrev HasEnergy (t : VTape R G) (M : UDual G → Measure ℝ) : Prop :=
  HasAffineHeight t.k.height (fun F => spectralEnergy M (fun z => F z))

variable [Arith.Compatible R]

structure Wave (t : VTape R G) (p : TimeMode G) (W : LProfile G → Prop) (a : ℝ) :
    Prop extends ExactWaves p W where
  pos : 0 < a
  d_kernel {P : LProfile G} (hP : W P) {u : ℝ} (hu : P.mass < u) :
    (t.k.T u).d (t.kernel u P) = ((-(t.k.mult * ((u - P.mass) * P.moment +
      a * (‖P.coord p‖ ^ 2 / p.dim))) : ℝ) : EReal)

def Realizes (t : VTape R G) (p : TimeMode G) (W : LProfile G → Prop) (a : ℝ)
    (V : Volume p.dim) : Prop :=
  ∀ {ι : Type} [Fintype ι] {D : Sq p.dim ι} {P : ι → ι → LProfile G},
    Herm p.alg D → SymEdges Finset.univ P → (∀ i j, W (P i j)) →
    (∀ i j, i ≠ j → (P i j).coord p = D j i) →
    V.v D = t.vol Finset.univ (width a D) P

namespace Valid

variable {t : VTape R G} {M : UDual G → Measure ℝ} (h : t.Valid) (ha : t.HasEnergy M)
include h ha

lemma d_ker_limit_energy {P : LProfile G} {c : ℝ} (hc : 0 ≤ c)
    (hP : P.HasEnergy M (ENNReal.ofReal c)) {u : ℝ} (hu : P.mass < u) :
    Tendsto (fun T => (t.k.T u).d (t.k.ker u (P.trunc T))) atTop
      (𝓝 ((-(t.k.mult * ((u - P.mass) * P.moment + c)) : ℝ) : EReal)) := by
  apply h.d_ker_limit ha hu (fun T => (hP.lt_top T).ne)
  simpa only [Function.comp_def, ENNReal.toReal_ofReal hc] using
    (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hP.tendsto

lemma d_kernel_null {P : LProfile G} (hP : P.HasEnergy M 0) {u : ℝ} (hu : P.mass < u) :
    (t.k.T u).d (t.kernel u P) =
      ((-(P.moment * (t.k.mult * (u - P.mass))) : ℝ) : EReal) := by
  apply le_antisymm (h.d_kernel_le P hu.le)
  apply h.d_kernel_ge (P.mass_nonneg.trans hu.le)
  convert h.d_ker_limit_energy ha le_rfl (by simpa) hu using 1
  ring_nf

theorem wave {p : TimeMode G} {W : LProfile G → Prop} (hp : 0 < p.cost M)
    (hw : ExactWaves p W) (he : ExactEnergy M p W) :
    t.Wave p W (p.cost M) := by
  refine ⟨hw, hp, ?_⟩
  intro P hP u hu
  obtain ⟨Q,hQ,hq,hm⟩ := hw.onto_tiny (p.alg.neg_mem (P.coord_mem p)) (sub_pos.mpr hu)
  have hu' : (P + Q).mass < u := by rw [LProfile.mass_add]; linarith
  apply h.d_kernel_eq P Q hu'.le (h.d_ker_limit_energy ha (by positivity) (he hP) hu)
  convert h.d_ker_limit_energy ha (by positivity) (he (hw.add hP hQ)) hu' using 1
  rw [LProfile.coord_add, hq, add_neg_cancel, norm_zero]
  ring_nf

end Valid
end VTape

class VolumeGeometry : Prop where
  exists_volume {R : Arith} {G : Type} [Group G] [TopologicalSpace G]
      [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G] [Arith.Ambient R]
      {t : VTape R G} {m : ℝ} (ht : t.k.Good t.s m)
      {p : TimeMode G} {W : LProfile G → Prop} {a : ℝ} (hw : t.Wave p W a) :
    ∃ V, Laws p.alg a V ∧ t.Realizes p W a V

class MaskGeometry : Prop where
  hasMasks {R : Arith} {G : Type} [Group G] [TopologicalSpace G]
      [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G] [Arith.Ambient R]
      {t : VTape R G} {m : ℝ} (ht : t.k.Good t.s m)
      {p : TimeMode G} {W : LProfile G → Prop} {a : ℝ} (hw : t.Wave p W a) :
    t.HasMasks

theorem VTape.volumeInput [T2Space G] [SecondCountableTopology G] [Arith.Ambient R]
    [KernelAPI] [VolumeGeometry]
    {t : VTape R G} {m : ℝ} (ht : t.k.Good t.s m)
    {M : UDual G → Measure ℝ} (ha : t.HasEnergy M) :
    VolumeInput M := by
  intro p hp W hw he
  obtain ⟨V,hv,_⟩ := VolumeGeometry.exists_volume ht ((VTape.valid ht).wave ha hp hw he)
  exact ⟨V,hv⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
