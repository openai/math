module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Drift
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Hilbert

/-!
# Eigenformula for pair laws
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace

variable {L : Lab}


namespace Mode

open MeasureTheory.Langlands

private lemma integral_poly (X : UDual L.H) (A : X.Mat) (g h : L.H) :
    (∫ r, X.poly A (h * (r*g*r⁻¹)) ∂haarProb L.H) =
      (X.char g / X.dim) * X.poly A h := by
  let B := A * X.ρ h
  have hint (i j) :
      Integrable (fun r => B i j * X.ρ (r*g*r⁻¹) j i) (haarProb L.H) := by
    have hc : Continuous (fun r => B i j * X.coeff j i (r*g*r⁻¹)) := by fun_prop
    exact (compactSignal hc).integrable
  simp_rw [X.poly_mul_left A h, X.poly_apply]
  change (∫ r, (X.dim : ℂ) * (∑ i, ∑ j, B i j * X.ρ (r*g*r⁻¹) j i) ∂haarProb L.H) =
    _ * ((X.dim : ℂ) * ∑ i, B i i)
  rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => hint i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hint _ j), integral_const_mul, X.integral_ρ_conj]
  simp [← Finset.sum_mul]
  ring

private lemma stamp_avg (X : UDual L.H) (A : X.Mat) (g h : L.A) :
    (∫ r, stamp X A ↑(h * (r*g*r⁻¹)) ∂haarProb L.A) =
      (X.char (L.q g) / X.dim) * stamp X A h := by
  simp only [stamp, Pi.smul_apply, Lab.extend_coe, map_mul, map_inv, Complex.real_smul]
  have hm : Continuous (fun z => X.poly A (L.q h * (z * L.q g * z⁻¹))) := by fun_prop
  rw [integral_const_mul, Lab.integral_q hm.aestronglyMeasurable, integral_poly]
  ring

variable (f g : Frame L)

private lemma align (a b : L.A) :
    (∫ k, conj (f (slide k a)) * g (slide k b) ∂palms L) =
      ∫ l : L.A, conj (f l) *
        (∫ r : L.A, g ↑(l * (r * (a⁻¹ * b) * r⁻¹)) ∂haarProb L.A) ∂haarProb L.A := by
  rw [palms, integral_prod]
  · simp_rw [← integral_const_mul]
    rw [integral_integral_swap (f := fun (l r : L.A) => conj (f l) * g ↑(l * (r * (a⁻¹ * b) * r⁻¹)))]
    · congr 1; funext r
      rw [← integral_mul_right_eq_self
        (fun l : L.A => conj (f l) * g ↑(l * (r * (a⁻¹ * b) * r⁻¹))) (a*r⁻¹)]
      congr 1; funext l
      rw [slide_coe, slide_coe, mul_assoc,
        show l * (a*r⁻¹) * (r * (a⁻¹ * b) * r⁻¹) = l * b * r⁻¹ by group]
    · exact (pull (Frame.both_signal f g) (g := fun p : Hands L =>
        (p.1, ((p.1 * (p.2 * (a⁻¹*b) * p.2⁻¹) : L.A) : L.G))) (by fun_prop)).integrable
  · exact (pull (Frame.both_signal f g) (g := fun k => (slide k a,slide k b))
      (by fun_prop)).integrable

private lemma wave_point (X : UDual L.H) (hx : X ≠ 1)
    (hg : (wave X hx).facet g = g) (x y : L.G) :
    (∫ k, conj (f (slide k x)) * g (slide k y) ∂palms L) =
      ((L.r : ℂ) / X.dim) * relative X (x,y) * ⟪f,g⟫_ℂ := by
  obtain ⟨A,hA⟩ := ((wave X hx).slot_iff _).mpr hg
  have zo {z : L.G} (hz : z ∉ L.A) : g z = 0 := by
    rw [hA]
    exact Lab.port_blank _ hz
  have hin : (∫ l : L.A, conj (f l) * g l ∂haarProb L.A) = L.r * ⟪f,g⟫_ℂ := by
    have p := (Lab.port_integral_mul (L := L) (g := fun x => conj (f x) * g x) (fun _ => 1)).symm
    simp only [one_mul] at p
    rw [p, Frame.inner_def, ← integral_const_mul]
    congr 1; funext z
    induction z using Lab.byAdmission with
    | yes => simp
    | no z hz => simp [zo hz]
  by_cases hy : y ∈ L.A
  swap
  · simp [zo (slide_blank _ hy),relative,hy]
  induction x using Lab.byAdmission with
  | yes a =>
    let b : L.A := ⟨y,hy⟩
    rw [align f g a b]
    have he (d l : L.A) :
        (∫ r, g ↑(l * (r*d*r⁻¹)) ∂haarProb L.A) =
          (X.char (L.q d) / X.dim) * g l := by rw [hA, stamp_avg]
    simp_rw [he, mul_left_comm (conj _) (X.char _ / _), integral_const_mul]
    rw [hin, map_mul, map_inv]
    have : relative X (a,y) = X.char ((L.q a)⁻¹ * L.q b) := dite_eq_left ⟨a.property,hy⟩
    rw [this]
    ring
  | no x h =>
    have hv : g = port (Film.poly X A) := DFunLike.coe_injective hA
    simp_rw [f.slide_blank_eq _ h, integral_const_mul, hands_average]
    rw [hv]
    simp [Frame.blank_mul_port, Film.mean_poly X hx,relative,h]

private lemma blank_point (h : 1 < L.r) (hg : (blank h).facet g = g) (x y : L.G) :
    (∫ k, conj (f (slide k x)) * g (slide k y) ∂palms L) =
      conj (mean f) * g y + L.contrast x * L.contrast y *
        (⟪f,g⟫_ℂ / ((L.r : ℂ) - 1)) := by
  let i := blank h
  obtain ⟨a,ha⟩ := i.slot_facet f
  obtain ⟨b,hb⟩ := (i.slot_iff g).mpr hg
  have key {u : Frame L} {c : ℂ} (e : ⇑u = c • L.contrast) : u = c • i.e :=
    DFunLike.coe_injective (by simp [e,i, Mode.e])
  have ih : ⟪f,g⟫_ℂ = conj a * b * ((L.r : ℂ) - 1) := by
    rw [← hg, i.adjoint, key ha]
    conv => lhs; rw [key hb]
    rw [inner_smul_left, inner_smul_right, ← Frame.rev_inner,rev_e,square,e_one]
    simp [i, peak,mul_assoc]
  have sh k : g (slide k y) = g y := by
    rw [key hb]
    simp only [i,Mode.e,coe_smul,Pi.smul_apply,slide_blank_frame]
  simp_rw [sh, integral_mul_const, integral_conj, hands_average]
  have hne : (L.r : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_pos.mpr h).ne'
  have hb' : Frame.blank L * f = i.facet f := i.comm f
  have re : conj (L.contrast x) = L.contrast x := by
    rw [← Frame.coe_blank]
    exact DFunLike.congr_fun Frame.star_blank x
  rw [ih,hb',ha,hb]
  simp [hne,re]
  ring

theorem echo {μ : Pair L} (hμ : Coupled μ) (i : Mode L) (hg : i.facet g = g) :
    (∫ p, conj (f p.1) * g p.2 ∂drift μ) = i.coeff μ * ⟪f,g⟫_ℂ := by
  have := hμ.prob
  cases i with
  | scalar =>
    obtain ⟨c,hc⟩ := (scalar.slot_iff _).mpr hg
    rw [Frame.inner_def,hc,coeff,one_mul]
    rw [← integral_map measurable_fst.aemeasurable
      (f := fun x => conj (f x) * c) (by fun_prop), hμ.drifted.left]
  | wave X hx =>
    rw [drift_integral μ (Frame.both_signal ..)]
    simp [both,wave_point f g X hx hg,integral_mul_const, integral_const_mul,coeff]
  | blank h =>
    have hzero : mean g = 0 := by rw [← hg]; simp [facet_def,mean_mul,e]
    have hz : (∫ p, g p.2 ∂μ) = 0 := by
      rw [← integral_map measurable_snd.aemeasurable g.measurable.aestronglyMeasurable,
        hμ.right]
      exact hzero
    rw [drift_integral μ (Frame.both_signal ..)]
    simp only [both, blank_point f g h hg]
    rw [integral_add, integral_const_mul, hz, integral_mul_const,coeff]
    · ring
    · exact (pull g.signal measurable_snd).integrable.const_mul _
    · rw [← Frame.coe_blank]
      exact ((pull (Frame.blank L).signal measurable_fst).mul
        (pull (Frame.blank L).signal measurable_snd)).integrable.mul_const _

private lemma echo_flip' {μ : Pair L} (hμ : Coupled μ) (i : Mode L) (hg : i.facet g = g) :
    (∫ p, conj (f p.2) * g p.1 ∂drift μ) =
      i.coeff (μ.map Prod.swap) * ⟪f,g⟫_ℂ := by
  have := hμ.prob
  rw [← echo f g hμ.swap i hg, drift_swap,
    integral_map measurable_swap.aemeasurable (Frame.both_signal ..).measurable.aestronglyMeasurable]
  rfl

private lemma peak_inner (i : Mode L) : ⟪i.e,i.e⟫_ℂ = i.peak := by
  rw [← Frame.rev_inner,rev_e,square,e_one]

lemma coeff_swap {μ : Pair L} (hμ : Coupled μ) (i : Mode L) :
    i.coeff (μ.map Prod.swap) = conj (i.coeff μ) := by
  apply mul_right_cancel₀ (b := (i.peak : ℂ)) (by exact_mod_cast i.peak_pos.ne')
  have h := congrArg (starRingEnd ℂ) (echo i.e i.e hμ i i.facet_e)
  rw [peak_inner, map_mul, Complex.conj_ofReal] at h
  rw [← h, ← peak_inner, ← echo_flip' _ _ hμ i i.facet_e, ← integral_conj]
  simp [mul_comm]

theorem echo_flip {μ : Pair L} (hμ : Coupled μ) (i : Mode L) (hg : i.facet g = g) :
    (∫ p, conj (f p.2) * g p.1 ∂drift μ) = conj (i.coeff μ) * ⟪f,g⟫_ℂ := by
  rw [echo_flip' f g hμ i hg, i.coeff_swap hμ]

lemma coeff_bound {μ : Pair L} (hμ : Coupled μ) (i : Mode L) : ‖i.coeff μ‖ ≤ 1 := by
  have := hμ.drifted.prob
  apply le_of_mul_le_mul_right _ i.peak_pos
  have hr : ‖(i.peak : ℂ)‖ = i.peak := by simp [i.peak_pos.le]
  conv => lhs; rw [← hr]
  rw [one_mul, ← norm_mul, ← peak_inner, ← echo i.e i.e hμ i i.facet_e]
  refine (norm_integral_le_integral_norm ..).trans ?_
  simp only [norm_mul, Complex.norm_conj]
  refine (integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (pull i.e.signal measurable_fst).memLp (pull i.e.signal measurable_snd).memLp).trans ?_
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  norm_cast
  have hm : Measurable (fun x => ‖i.e x‖^2) := by fun_prop
  rw [← integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable,
    ← integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable,
    hμ.drifted.left, hμ.drifted.right, ← Frame.norm_square, norm_e_sq,
    Real.mul_self_sqrt i.peak_pos.le]

open scoped Matrix

def relativeCell (X : UDual L.H) (p : L.Cell × L.Cell) : ℂ :=
  let τ := Sum.elim X.ρ (fun _ : Unit => 0)
  ((τ p.1.val)ᴴ * τ p.2.val).trace

lemma relativeCell_continuous (X : UDual L.H) : Continuous (relativeCell X) := by
  have ht : Continuous (Sum.elim X.ρ (fun _ : Unit => 0)) :=
    X.urep.continuous_ρ.sumElim continuous_const
  exact (((ht.comp (continuous_subtype_val.comp continuous_fst)).matrix_conjTranspose).mul
    (ht.comp (continuous_subtype_val.comp continuous_snd))).matrix_trace

lemma relative_eq (X : UDual L.H) (p : L.G × L.G) :
    relative X p = relativeCell X (L.label p.1, L.label p.2) := by
  simp [relative,relativeCell,Lab.label,Lab.raw,URep.char,UDual.char]
  split_ifs with h h₁ h₂ <;> simp_all [X.urep.ρ_inv]

lemma coeff_wave_cell (μ : Pair L) (X : UDual L.H) (hx : X ≠ 1) :
    (wave X hx).coeff μ = ((L.r : ℂ) / X.dim) *
      ∫ p, relativeCell X p ∂μ.map (fun p => (L.label p.1,L.label p.2)) := by
  rw [coeff, integral_map (by fun_prop) (relativeCell_continuous X).aestronglyMeasurable]
  simp_rw [relative_eq]

lemma relative_integrable (μ : Pair L) [IsFiniteMeasure μ] (X : UDual L.H) :
    Integrable (relative X) μ := by
  rw [funext (relative_eq X)]
  exact (compactSignal ((relativeCell_continuous X).comp (by fun_prop))).integrable

end Mode

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
