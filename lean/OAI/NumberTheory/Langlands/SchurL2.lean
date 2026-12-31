module

public import OAI.NumberTheory.Langlands.HilbRep.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import OAI.NumberTheory.Langlands.HilbRep.Schur
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Group.Integral

/-!
# Schur orthogonality

For an irreducible unitary representation with a square-integrable coefficient.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter Topology MeasureTheory WithLp
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {Ω : Type*} [MeasurableSpace Ω]
  (μ : Measure Ω) (f : Ω → E →L[ℂ] ℂ)

local notation "H" => WithLp 2 (E × Lp ℂ 2 μ)

private def graph : Submodule ℂ H where
  carrier := {p | ∀ᵐ x ∂μ, p.snd x = f x p.fst}
  zero_mem' := by
    change ∀ᵐ x ∂μ, (0 : Lp ℂ 2 μ) x = f x 0
    simp only [map_zero]
    exact Lp.coeFn_zero ℂ 2 μ
  add_mem' {p q} hp hq := by
    change ∀ᵐ x ∂μ, (p.snd + q.snd) x = f x (p.fst + q.fst)
    filter_upwards [hp, hq, Lp.coeFn_add p.snd q.snd] with x hx hy h
    rw [h, Pi.add_apply, hx, hy, map_add]
  smul_mem' c p hp := by
    change ∀ᵐ x ∂μ, (c • p.snd) x = f x (c • p.fst)
    filter_upwards [hp, Lp.coeFn_smul c p.snd] with x hx h
    rw [h, Pi.smul_apply, hx, map_smul]

omit [CompleteSpace E] in
private lemma closed_graph : IsClosed (graph μ f : Set H) := by
  apply IsSeqClosed.isClosed
  intro p q hp h
  change ∀ n, ∀ᵐ x ∂μ, (p n).snd x = f x (p n).fst at hp
  have h1 : Tendsto (fun n => (p n).fst) atTop (𝓝 q.fst) :=
    ((fstL 2 ℂ E (Lp ℂ 2 μ)).continuous.tendsto q).comp h
  have h2 : Tendsto (fun n => (p n).snd) atTop (𝓝 q.snd) :=
    ((sndL 2 ℂ E (Lp ℂ 2 μ)).continuous.tendsto q).comp h
  obtain ⟨φ, hφ, hφ'⟩ := (tendstoInMeasure_of_tendsto_Lp h2).exists_seq_tendsto_ae
  change ∀ᵐ x ∂μ, q.snd x = f x q.fst
  filter_upwards [ae_all_iff.mpr hp, hφ'] with x hx he
  simp_rw [hx] at he
  exact tendsto_nhds_unique he
    (((f x).continuous.tendsto _).comp (h1.comp hφ.tendsto_atTop))

/-- The positive form on the (possibly incomplete, possibly not dense) L²-vector subspace
has an everywhere-defined resolvent. -/
public lemma exists_l2_resolvent :
    ∃ T : E →L[ℂ] E,
      (∀ x, MemLp (fun ω => f ω (T x)) 2 μ) ∧
      ∀ x y, MemLp (fun ω => f ω y) 2 μ →
        ⟪x, y⟫_ℂ = ⟪T x, y⟫_ℂ + ∫ ω, ⟪f ω (T x), f ω y⟫_ℂ ∂μ := by
  let i : E →L[ℂ] H := (prodContinuousLinearEquiv ..).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ..)
  have : CompleteSpace (graph μ f) := (closed_graph μ f).completeSpace_coe
  let S := (graph μ f).starProjection.comp i
  let T := (fstL ..).comp S
  have he (x) : ∀ᵐ ω ∂μ, (S x).snd ω = f ω (T x) :=
    (graph μ f).starProjection_apply_mem (i x)
  refine ⟨T, fun x => (Lp.memLp (S x).snd).ae_eq (he x), ?_⟩
  intro x y hy
  let q := hy.toLp _
  have hq : ∀ᵐ ω ∂μ, q ω = f ω y := hy.coeFn_toLp
  have h := Submodule.starProjection_inner_eq_zero (i x) (toLp 2 (y, q))
    (show toLp 2 (y, q) ∈ graph μ f from hq)
  rw [inner_sub_left, sub_eq_zero] at h
  change ⟪x, y⟫_ℂ + ⟪(0 : Lp ℂ 2 μ), q⟫_ℂ =
    ⟪T x, y⟫_ℂ + ⟪(S x).snd, q⟫_ℂ at h
  rw [inner_zero_left, add_zero, L2.inner_def] at h
  rw [h]
  congr 1
  apply integral_congr_ae
  filter_upwards [he x, hq] with ω hx hy'
  rw [hx, hy']

end OAI.NumberTheory.Langlands
end

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G] {π : HilbRep G}
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

namespace Square

private abbrev c (a x : π) (g : G) := ⟪a, π.ρ g x⟫_ℂ

private def B (μ : Measure G) (a b x y : π) : ℂ :=
  ∫ g, ⟪c a x g, c b y g⟫_ℂ ∂μ

omit [IsTopologicalGroup G] [BorelSpace G] [μ.IsHaarMeasure] [μ.IsMulRightInvariant] in
private lemma conj_B (a b x y : π) : conj (B μ a b x y) = B μ b a y x := by
  simp_rw [B, ← integral_conj, inner_conj_symm]

omit [μ.IsHaarMeasure] in
private lemma translate (g : G) (a x y : π) :
    B μ a a (π.ρ g x) y = B μ a a x (π.ρ g⁻¹ y) := by
  unfold B c
  rw [← integral_mul_right_eq_self _ g⁻¹]
  simp_rw [π.ρ_mul, π.ρ_inv_ρ]

omit [μ.IsHaarMeasure] in
private lemma translate_mem (g : G) {a x : π} (hx : MemLp (c a x) 2 μ) :
    MemLp (c a (π.ρ g x)) 2 μ := by
  have h : c a (π.ρ g x) = c a x ∘ (· * g) := by
    funext t; simp [c]
  rw [h]
  exact hx.comp_measurePreserving (measurePreserving_mul_right μ g)

omit [μ.IsHaarMeasure] in
private lemma first (hu : π.Unitary) (hi : π.Irred)
    {a e : π} (he : e ≠ 0) (ha : MemLp (c a e) 2 μ) :
    (∀ x, MemLp (c a x) 2 μ) ∧
      ∃ d : ℂ, ∀ x y, B μ a a x y = d * ⟪x,y⟫_ℂ := by
  obtain ⟨T,hT,h⟩ := exists_l2_resolvent μ (fun g => (innerSL ℂ a).comp (π.ρ g))
  change ∀ x, MemLp (c a (T x)) 2 μ at hT
  change ∀ x y, MemLp (c a y) 2 μ → ⟪x,y⟫_ℂ = ⟪T x,y⟫_ℂ + B μ a a (T x) y at h
  have h' (x y) (hx : MemLp (c a x) 2 μ) : ⟪x,y⟫_ℂ = ⟪x,T y⟫_ℂ + B μ a a x (T y) := by
    simpa only [map_add, inner_conj_symm, conj_B] using congrArg (starRingEnd ℂ) (h y x hx)
  have ht : π.Intertwines π T := by
    intro g x
    apply ext_inner_right ℂ
    intro y
    rw [h' _ y (hT (π.ρ g x)), ← h _ _ (hT y), hu.inner_left,
      h _ _ (translate_mem _ (hT y)), ← translate, ← hu.inner_left,
      ← h' _ _ (translate_mem _ (hT x))]
  obtain ⟨r,rT⟩ := ht.exists_scalar hu hi
  have hr (x) : T x = r • x := DFunLike.congr_fun rT x
  have rn : r ≠ 0 := by
    intro rz
    have := h e e ha
    rw [hr, rz] at this
    simp [B, c, he] at this
  have ht' (x) : T (r⁻¹ • x) = x := by rw [hr, smul_smul, mul_inv_cancel₀ rn, one_smul]
  have hall (x) : MemLp (c a x) 2 μ := by rw [← ht' x]; exact hT _
  refine ⟨hall, conj r⁻¹ - 1, fun x y => ?_⟩
  have ht'' := h (r⁻¹ • x) y (hall _)
  rw [ht', inner_smul_left] at ht''
  rw [sub_mul, one_mul, ht'', add_sub_cancel_left]

variable [μ.IsInvInvariant]

omit [μ.IsHaarMeasure] [μ.IsMulRightInvariant] in
private lemma swap_mem (hu : π.Unitary) {a x : π} (h : MemLp (c a x) 2 μ) :
    MemLp (c x a) 2 μ := by
  have he : c x a = starRingEnd ℂ ∘ (c a x ∘ Inv.inv) := by
    funext g
    simp only [c, Function.comp_apply, inner_conj_symm]
    rw [hu.inner_right]
  rw [he]
  exact (h.comp_measurePreserving (show MeasurePreserving Inv.inv μ μ from
    ⟨measurable_inv, μ.inv_eq_self⟩)).star

omit [μ.IsHaarMeasure] [μ.IsMulRightInvariant] in
private lemma swap (hu : π.Unitary) (a b x y : π) :
    B μ a b x y = B μ y x b a := by
  have he (z w : π) (g) : c z w g⁻¹ = conj (c w z g) := by
    rw [c, c, inner_conj_symm, hu.inner_left]
  unfold B
  rw [← integral_inv_eq_self]
  apply integral_congr_ae
  refine .of_forall fun g => ?_
  beta_reduce
  rw [he, he, RCLike.inner_apply', RCLike.inner_apply', starRingEnd_self_apply, mul_comm]

omit [IsTopologicalGroup G] [BorelSpace G] [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    [μ.IsInvInvariant] in
private lemma polarize (a b : π) (hm : ∀ a x : π, MemLp (c a x) 2 μ)
    (r : ℂ) (h : ∀ x : π, B μ a b x x = r * ⟪x,x⟫_ℂ) (x y : π) :
    B μ a b x y = r * ⟪x,y⟫_ℂ := by
  have hu (a : π) (z : ℂ) (g) :
      c a (x + z • y) g = c a x g + z • c a y g := by
    simp [c, inner_add_right, inner_smul_right]
  have hi (x y) : Integrable (fun g => ⟪c a x g, c b y g⟫_ℂ) μ := by
    simp_rw [RCLike.inner_apply']
    exact (hm a x).star.integrable_mul (hm b y)
  have he (z : ℂ) :
      z * B μ a b x y + conj z * B μ a b y x =
      z * (r * ⟪x,y⟫_ℂ) + conj z * (r * ⟪y,x⟫_ℂ) := by
    have hx := h x
    have hy := h y
    have hz := h (x + z • y)
    unfold B at *
    simp only [hu, inner_add_right, inner_smul_right] at hz
    simp only [inner_add_left, inner_smul_left] at hz
    rw [integral_add, integral_const_mul,
      integral_add (hi x x) ((hi y x).const_mul (conj z)),
      integral_add (hi x y) ((hi y y).const_mul (conj z)),
      integral_const_mul, integral_const_mul, hx, hy] at hz
    · linear_combination hz
    · exact (hi x x).add ((hi y x).const_mul _)
    · exact ((hi x y).add ((hi y y).const_mul _)).const_mul _
  have h1 := he 1
  have hi' := he Complex.I
  rw [map_one] at h1
  rw [Complex.conj_I] at hi'
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination (Complex.I * h1 + hi')/2

/-! Starting with normalized diagonal coefficient, the constant equals its L² integral. -/

private lemma orthogonal (hu : π.Unitary) (hi : π.Irred)
    {e : π} (he : ‖e‖ = 1) (h : MemLp (c e e) 2 μ) :
    ∃ d : ℝ, 0 < d ∧ (∀ a x : π, MemLp (c a x) 2 μ) ∧
    ∀ a b x y : π, B μ a b x y = d * ⟪b, a⟫_ℂ * ⟪x, y⟫_ℂ := by
  have he' : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)
  have he1 : ⟪e,e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; simp
  let d := ∫ g, ‖c e e g‖ ^ 2 ∂μ
  have hd : 0 < d := by
    have hc : Continuous (c e e) := continuous_const.inner (π.continuous_ρ _)
    have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
    apply integral_pos_of_integrable_nonneg_nonzero (hc.norm.pow 2) hi
      (fun _ => sq_nonneg _) (x := 1)
    change ‖c e e 1‖ ^ 2 ≠ 0
    rw [c, π.ρ_one, he1]
    simp
  have hd' : B μ e e e e = d := by
    unfold B d
    simp_rw [inner_self_eq_norm_sq_to_K]
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_pow]
    rfl
  obtain ⟨hem,r,re⟩ := first hu hi he' h
  rw [re, he1, mul_one] at hd'
  subst r
  have ht (x : π) := first hu hi he' (swap_mem hu (hem x))
  have hm := fun a => (ht a).1
  refine ⟨d, hd, hm, fun a b => polarize a b hm _ ?_⟩
  intro x
  obtain ⟨t,ht⟩ := (ht x).2
  have ht' := ht e e
  rw [swap hu, re, he1, mul_one] at ht'
  rw [swap hu, ht, ← ht', mul_right_comm]

end Square

/-- Schur orthogonality from one square-integrable diagonal coefficient. -/
theorem schur_orthogonality (hu : π.Unitary) (hi : π.Irred)
    [μ.IsInvInvariant] {e : π} (he : ‖e‖ = 1)
    (h : MemLp (fun g => ⟪e, π.ρ g e⟫_ℂ) 2 μ) :
    ∃ d : ℝ, 0 < d ∧ (∀ a x : π, MemLp (fun g => ⟪a, π.ρ g x⟫_ℂ) 2 μ) ∧
      ∀ a b x y : π,
      (∫ g, conj ⟪a, π.ρ g x⟫_ℂ * ⟪b, π.ρ g y⟫_ℂ ∂μ) =
        d * ⟪b, a⟫_ℂ * ⟪x, y⟫_ℂ := by
  obtain ⟨d,hd,hm,hf⟩ := Square.orthogonal hu hi he h
  refine ⟨d,hd,hm,fun a b x y => ?_⟩
  rw [← hf]
  unfold Square.B
  simp_rw [RCLike.inner_apply']

end OAI.NumberTheory.Langlands.HilbRep
