module

public import OAI.NumberTheory.ShaAV.Taylor.PacketKit
public import OAI.NumberTheory.ShaAV.Taylor.Basic
public import OAI.NumberTheory.ShaAV.Taylor.Interpolation
public import OAI.NumberTheory.ShaAV.Metric.Aff

/-!
# Integral coordinates at each frame

Fix a finite world at which
* the metric slack is 1 (in particular canonical metric = naive metric),
* translated parameters have integral series in peak frames,
* origin packet interpolation holds.

For any point of the variety and any choice of peaking coordinate (a `Frame`),
translate the fixed parameters from the origin to that point and consider
the affine coordinates of this formal arc in the chosen frame (`series`).
We set up algebra in the packet over the valuation ring. Our goal
is packet interpolation through homogeneous polynomials evaluated at this
tuple (`coords` in the packet).

The valuation ring and unit lemma here parallel
`ShaFiniteness/Jets/Interpolation.lean` and `BSD/AG/Metric/ValRing.lean`;
we restate/adapt these small bits to restrict dependencies.
-/

public section
noncomputable section
namespace SAV.Packet

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
open MvPowerSeries
open MvPolynomial (aeval)

variable {q : Nat.Primes}

/-- The subring of integral elements. -/
@[expose] def ball (e : OAI.NumberTheory.ShaFiniteness.Pad q) : Subring ℂ :=
  (cpInt q).toSubring.comap e

section Ball

variable {e : OAI.NumberTheory.ShaFiniteness.Pad q}

theorem mem_ball {x : ℂ} : x ∈ ball e ↔ (World.fin e).v x ≤ 1 := Iff.rfl

theorem ball_unit {x : ball e} (h : 1 ≤ (World.fin e).v x) : IsUnit x := by
  have hi : (x : ℂ)⁻¹ ∈ ball e := by
    rw [mem_ball, map_inv₀]
    exact inv_le_one_of_one_le₀ h
  have hx : (x : ℂ) ≠ 0 := by
    intro hx
    rw [hx, map_zero] at h
    exact not_le_of_gt zero_lt_one h
  exact isUnit_iff_exists_inv.mpr ⟨⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ hx)⟩

variable {σ τ : Type*}

/-- Pull back a series with integral coefficients. -/
def pull (y : MvPowerSeries σ ℂ) (hy : ∀ d, (World.fin e).v (coeff d y) ≤ 1) :
    MvPowerSeries σ (ball e) :=
  fun d ↦ ⟨coeff d y, mem_ball.mpr (hy d)⟩

theorem map_pull (y : MvPowerSeries σ ℂ) (hy : ∀ d, (World.fin e).v (coeff d y) ≤ 1) :
    map (ball e).subtype (pull y hy) = y := by
  ext d
  rw [coeff_map]
  rfl

theorem map_injective (e : OAI.NumberTheory.ShaFiniteness.Pad q) :
    Function.Injective (map (σ := σ) (ball e).subtype) := by
  intro x y h
  refine MvPowerSeries.ext fun d ↦ ?_
  have := congrArg (coeff d) h
  rw [coeff_map, coeff_map] at this
  exact Subtype.ext this

theorem lift_poly {P : MvPolynomial τ ℂ} {k : ℕ} (hP : P.IsHomogeneous k)
    (hc : ∀ d, (World.fin e).v (P.coeff d) ≤ 1) :
    ∃ Q : MvPolynomial τ (ball e), Q.IsHomogeneous k ∧ Q.map (ball e).subtype = P := by
  have h : P ∈ Set.range (MvPolynomial.map (ball e).subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc'
    obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc'
    exact ⟨⟨_, mem_ball.mpr (hc d)⟩, rfl⟩
  obtain ⟨Q, rfl⟩ := h
  exact ⟨Q, .of_map (ball e).subtype_injective hP, rfl⟩

theorem coeff_poly (Q : MvPolynomial τ (ball e)) (d : τ →₀ ℕ) :
    (World.fin e).v ((Q.map (ball e).subtype).coeff d) ≤ 1 := by
  rw [MvPolynomial.coeff_map]
  exact mem_ball.mp (Q.coeff d).property

theorem map_aeval (f : τ → MvPowerSeries σ (ball e)) (Q : MvPolynomial τ (ball e)) :
    map (ball e).subtype (aeval f Q) =
      aeval (fun i ↦ map (ball e).subtype (f i)) (Q.map (ball e).subtype) := by
  rw [MvPolynomial.map_aeval]
  have h : (map (σ := σ) (ball e).subtype).comp (algebraMap _ _) =
      (algebraMap ℂ _).comp (ball e).subtype := by
    refine RingHom.ext fun x ↦ ?_
    exact map_C (σ := σ) (ball e).subtype x
  rw [h, ← MvPolynomial.eval₂Hom_map_hom]
  rfl

end Ball

variable (X : AV) (e : OAI.NumberTheory.ShaFiniteness.Pad q)

/-- A peaking frame. -/
structure Frame where
  z : X
  i : X.ι
  peak : X.Peak (.fin e) z i

namespace Frame

variable {X e} (a : Frame X e)

theorem exists_frame (e : OAI.NumberTheory.ShaFiniteness.Pad q) (z : X) : ∃ a : Frame X e, a.z = z := by
  obtain ⟨i, hi⟩ := X.exists_peak (.fin e) z
  exact ⟨⟨z, i, hi⟩, rfl⟩

/-- Base coordinates over the integral ring. -/
def val (j : X.ι) : ball e :=
  ⟨X.aff a.z a.i j, mem_ball.mpr (a.peak.aff_le j)⟩

theorem coe_val (j : X.ι) : (a.val j : ℂ) = X.aff a.z a.i j := by rfl

variable [NNData]

/-- Fixed origin parameters translated to this frame's center. -/
@[expose] def arc : X.Arc (Fin X.g) := X.lift a.z + X.param.arc 0

theorem base_arc : a.arc.base = a.z := by simp [arc]

theorem ne_arc : X.coord a.arc.base a.i ≠ 0 := by
  rw [a.base_arc]
  exact a.peak.ne

end Frame

variable [NNData]

/-- Hypotheses at our good finite world. -/
class Good : Prop where
  slack : X.slack (.fin e) = 1
  jet : X.GoodJet q
  integ (a : Frame X e) (j d) : (World.fin e).v (coeff d (a.arc.aff a.i j)) ≤ 1

variable {X e} [Good X e]

namespace Frame

variable (a : Frame X e)

/-- Affine series over the integral ring. -/
def series (j : X.ι) : MvPowerSeries (Fin X.g) (ball e) :=
  pull _ (Good.integ a j)

theorem map_series (j : X.ι) :
    map (ball e).subtype (a.series j) = a.arc.aff a.i j :=
  map_pull _ _

theorem series_self : a.series a.i = 1 :=
  map_injective e (by rw [a.map_series, map_one, a.arc.aff_self a.ne_arc])

theorem constantCoeff_series (j : X.ι) : constantCoeff (a.series j) = a.val j := by
  apply (ball e).subtype_injective
  rw [← constantCoeff_map, a.map_series, ← Aug.res_series, a.arc.res_aff, a.base_arc]
  rfl

variable (n : ℕ)

/-- Packet coordinates over the integral ring. -/
@[expose] def coords (j : X.ι) : Taylor X.wt n (ball e) :=
  Taylor.cut X.wt n (a.series j)

/-- Span of degree-one evaluations. -/
@[expose] def span : Submodule (ball e) (Taylor X.wt n (ball e)) :=
  Submodule.span (ball e) (Set.range (a.coords n))

theorem mem_span (j : X.ι) : a.coords n j ∈ a.span n :=
  Submodule.subset_span ⟨j, rfl⟩

theorem one_mem_span : 1 ∈ a.span n := by
  have h := a.mem_span n a.i
  rwa [coords, a.series_self, map_one] at h

theorem constantCoeff_coords (j : X.ι) : Taylor.constantCoeff (a.coords n j) = a.val j := by
  rw [coords, Taylor.constantCoeff_cut, a.constantCoeff_series]

theorem map_aeval_coords (Q : MvPolynomial X.ι (ball e)) :
    Taylor.map (ball e).subtype (aeval (a.coords n) Q) =
      Taylor.cut X.wt n (aeval (a.arc.aff a.i) (Q.map (ball e).subtype)) := by
  unfold coords
  rw [← MvPolynomial.comp_aeval_apply, Taylor.map_cut, map_aeval, funext a.map_series]

theorem fits {Q : MvPolynomial X.ι (ball e)} {y : MvPowerSeries (Fin X.g) ℂ}
    (hy : ∀ d, (World.fin e).v (coeff d y) ≤ 1)
    (h : aeval (a.coords n) Q = Taylor.cut X.wt n (pull y hy)) :
    Fits X (Q.map (ball e).subtype) a.z a.i n y := by
  have := congrArg (Taylor.map (ball e).subtype) h
  rw [a.map_aeval_coords, Taylor.map_cut, map_pull, Taylor.cut_eq_cut_iff] at this
  exact this

end Frame
end SAV.Packet
