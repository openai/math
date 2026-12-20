module

public import OAI.NumberTheory.ShaAV.Taylor.Origin
import OAI.NumberTheory.ShaAV.Inf.Standard

/-!
# The pair transport identity

We verify the key hypothesis of dyadic balancing at good worlds.
If four frames have centers `a=c+s`, `b=c-s`, products of coordinate
series at `a,b` are quadratics in coordinates at `c`, up to a single
unit in the ring of integral series. Indeed, apply the biquadratic
polynomials (`addPoly`) to frame coordinate tuples at `c` (varying)
and `s` (constant). Over ℂ, this gives the desired identity with a
common factor. The factor is itself integral: specialize to the output
coordinate given by the frames. The metric parallelogram and the peak
property show that its constant term is of norm one.

This suffices for the transport argument and yields single-frame
packet interpolation with a degree loss of two versus the origin.
-/

noncomputable section
namespace SAV.Packet.Frame

open MvPowerSeries OAI.NumberTheory.RankCircuits.EC
open MvPolynomial (aeval)

variable [NNData] {q : Nat.Primes} {X : AV} {e : OAI.NumberTheory.ShaFiniteness.Pad q}

/-- Varying and constant frame coordinates in Segre product. -/
private def segre [Good X e] (c s : Frame X e) (i : (X.prod X).ι) :
    MvPowerSeries (Fin X.g) (ball e) :=
  c.series (ofLex i).1 * C (s.val (ofLex i).2)

/-- The common factor taking Segre coordinates to `segre`. -/
private def scalar (c s : Frame X e) : MvPowerSeries (Fin X.g) ℂ :=
  Ring.inverse (c.arc.coord c.i) * C ((X.coord s.z s.i)⁻¹)

private theorem map_segre [Good X e] (c s : Frame X e) :
    (fun i ↦ map (ball e).subtype (segre c s i)) =
      scalar c s • (c.arc.pair (X.lift s.z)).coord := by
  funext k
  rw [segre, map_mul, map_series, map_C]
  let i := (ofLex k).1
  let j := (ofLex k).2
  change c.arc.aff c.i i * C (s.val j : ℂ) =
    scalar c s * (c.arc.coord i * C (X.coord s.z j))
  rw [s.coe_val, PV.aff, div_eq_mul_inv, map_mul, PV.Inf.aff, scalar]
  ring

private theorem mem_square [Good X e] (c s : Frame X e) (n : ℕ)
    {Q : MvPolynomial (X.prod X).ι (ball e)} (hQ : Q.IsHomogeneous 2) :
    Taylor.cut X.wt n (aeval (segre c s) Q) ∈ c.span n ^ 2 := by
  rw [MvPolynomial.comp_aeval_apply]
  have h : Submodule.span (ball e)
      (Set.range (fun i ↦ Taylor.cut X.wt n (segre c s i))) ≤ c.span n := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change Taylor.cut X.wt n (segre c s i) ∈ c.span n
    rw [segre, map_mul, Taylor.cut_C, Taylor.C_eq_algebraMap, mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (c.mem_span n _)
  apply pow_le_pow_left' h 2
  rw [mem_span_power]
  exact ⟨Q, hQ, rfl⟩

/-- The common factor taking output frame products to addition polynomial evaluations. -/
private def factor (a b c s : Frame X e) : MvPowerSeries (Fin X.g) ℂ :=
  c.arc.para (X.lift s.z) * scalar c s ^ 2 * (a.arc.coord a.i * b.arc.coord b.i)

variable [Good X e] [X.Standard]

private theorem factor_eq (a b c s : Frame X e)
    (ha : a.z = c.z + s.z) (hb : b.z = c.z - s.z) (i j : X.ι)
    {Q : MvPolynomial (X.prod X).ι (ball e)} (hQ : Q.map (ball e).subtype = X.addPoly i j) :
    map (ball e).subtype (aeval (segre c s) Q) =
      factor a b c s * (a.arc.aff a.i i * b.arc.aff b.i j) := by
  have ea : a.arc = c.arc + X.lift s.z := by
    rw [arc, ha, PV.Inf.lift_add, arc, add_right_comm]
  have eb : b.arc = c.arc - X.lift s.z := by
    rw [arc, hb, PV.Inf.lift_sub, arc]
    exact sub_add_eq_add_sub _ _ _
  rw [map_aeval, map_segre, hQ, PV.Inf.aeval_homogeneous_smul (X.addPoly_homogeneous i j),
    c.arc.addPoly_eval, ← ea, ← eb,
    ← a.arc.aff_mul_coord a.ne_arc i, ← b.arc.aff_mul_coord b.ne_arc j, factor]
  ring

variable [MetricKit] [X.Algebraic]

private theorem norm_factor (a b c s : Frame X e)
    (ha : a.z = c.z + s.z) (hb : b.z = c.z - s.z) :
    (World.fin e).v (constantCoeff (factor a b c s)) = 1 := by
  have hv := X.weight_para (.fin e) c.z s.z
  rw [← ha, ← hb] at hv
  simp only [X.weight_eq Good.slack] at hv
  have hC (x : ℂ) : Aug.res (C (σ := Fin X.g) x) = x := constantCoeff_C x
  rw [← Aug.res_series]
  simp only [factor, scalar, map_mul, map_pow, Aug.res_inverse, hC,
    PV.Inf.res_para, PV.lift_base, PV.Inf.reduce, base_arc, map_inv₀,
    a.peak.eq, b.peak.eq, c.peak.eq, s.peak.eq]
  rw [mul_assoc] at hv
  rw [mul_pow, hv, ← mul_inv, inv_mul_cancel₀]
  exact mul_ne_zero (X.size_pos _ _).ne' (X.size_pos _ _).ne'

private theorem pair (a b c s : Frame X e)
    (ha : a.z = c.z + s.z) (hb : b.z = c.z - s.z) (n : ℕ) :
    Below (a.span n * b.span n) (c.span n ^ 2) := by
  -- The biquadratics, integrally.
  choose Q hQ hmap using fun i j ↦
    lift_poly (e := e) (X.addPoly_homogeneous i j)
      (fun d ↦ (X.addPoly_coeff_le (.fin e) i j d).trans Good.slack.le)
  -- Integral lift of the common factor and unit property.
  let u := aeval (segre c s) (Q a.i b.i)
  have hu : map (ball e).subtype u = factor a b c s := by
    unfold u
    rw [factor_eq a b c s ha hb _ _ (hmap _ _), a.arc.aff_self a.ne_arc,
      b.arc.aff_self b.ne_arc, mul_one, mul_one]
  have hunit : IsUnit u := by
    refine isUnit_iff_constantCoeff.mpr (ball_unit ?_)
    change 1 ≤ (World.fin e).v ((ball e).subtype (constantCoeff u))
    rw [← constantCoeff_map, hu, norm_factor a b c s ha hb]
  -- Product identity integrally, then truncate.
  refine Below.span_pair (hunit.map (Taylor.cut X.wt n)) (fun i j ↦ ?_)
  have he : u * (a.series i * b.series j) = aeval (segre c s) (Q i j) := by
    apply map_injective e
    rw [map_mul, map_mul, hu, map_series, map_series, factor_eq a b c s ha hb _ _ (hmap i j)]
  rw [coords, coords, ← map_mul, ← map_mul, he]
  exact mem_square c s n (hQ i j)

/-- Integral packet interpolation at any translated center. -/
public theorem spans (z : Frame X e) {n m : ℕ} (hn : n ≤ m * X.e) :
    Spans (ball e) (z.coords n) (m + X.jetSlack + 2) := by
  obtain ⟨o, ho⟩ := exists_span_top X e hn
  refine spans_of_transport (fun t : Frame X e ↦ t.coords n)
    (fun t ↦ t.one_mem_span n) ?_ o _ ho z
  intro a c
  obtain ⟨s, hs⟩ := exists_frame e (a.z - c.z)
  obtain ⟨b, hb⟩ := exists_frame e (c.z - s.z)
  exact ⟨b, pair a b c s (by rw [hs, add_sub_cancel]) hb n⟩

end SAV.Packet.Frame
