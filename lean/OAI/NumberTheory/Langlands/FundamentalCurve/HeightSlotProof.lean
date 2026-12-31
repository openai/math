module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotSetup.SetupHeight
public import OAI.NumberTheory.Langlands.ED.Mix.ExactSplit
public import OAI.NumberTheory.Langlands.FundamentalCurve.API
import OAI.NumberTheory.Langlands.Dilates
import OAI.NumberTheory.Langlands.Profile.MeanOps
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ED.WidthReal

/-!
# Proof of the slot transform from the mixed kernel API

Paper 2, `fc:ht:slot`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ED ArithmeticIntersections Arith TimeGroup _root_.MeasureTheory WireSys
open scoped InnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- Cancel two signed inequalities using mass and moment. -/
private theorem cancel (g : Profile G) (m u b r d p : ℝ) (v : TimeGroup G → ℝ)
    (hm : 0 < m) (hu : 0 < u) (hv : Continuous v)
    (bound : ∀ neg,
      m * g.moment * r + m * g.mass * d + b * u +
        Mix.weight neg * u * (m * g.mass * p) ≤
      u * b + m * ∫ z, g z * (scale z * r + d + Mix.weight neg * u * v z) ∂kappa G) :
    g.mass * p = ∫ z, g z * v z ∂kappa G := by
  have i₁ : Integrable (fun z => scale z * g z * r) (kappa G) := by
    apply Integrable.mul_const
    simpa only [smul_eq_mul, mul_comm] using g.integrable_smul_continuous continuous_scale
  have i₂ := g.integrable.mul_const d
  have i₃ : Integrable (fun z => g z * v z) (kappa G) := g.integrable_smul_continuous hv
  let P := g.mass * p
  let Q := ∫ z, g z * v z ∂kappa G
  have h neg : Mix.weight neg * P ≤ Mix.weight neg * Q := by
    have a := bound neg
    simp_rw [show ∀ z, g z * (scale z * r + d + Mix.weight neg * u * v z) =
      scale z * g z * r + g z * d + (Mix.weight neg * u) * (g z * v z) by intro; ring] at a
    have i₁₂ : Integrable (fun z => scale z * g z * r + g z * d) (kappa G) := i₁.add i₂
    rw [integral_add i₁₂ (i₃.const_mul _), integral_add i₁ i₂,
      integral_mul_const, integral_mul_const, integral_const_mul] at a
    change _ ≤ u * b + m * (g.moment * r + g.mass * d + (Mix.weight neg * u) * Q) at a
    apply le_of_mul_le_mul_left _ (mul_pos hm hu)
    unfold P
    linear_combination a
  have ht : 4 * P ≤ 4 * Q := h true
  have hf : -4 * P ≤ -4 * Q := h false
  change P = Q
  linarith only [ht,hf]

variable [Division]
  {R : Arith} {s : Scalar R}

section

variable [R.NeutralTensor] {c : Bool} {D : R.wires.SubRightAct (TimeGroup G)}
  [HeightAPI] (h : D.HeightSetup s c)
  {A : Diagram Unit (D.sub.horiz c).R.B}
  (ha : (D.sub.scalar s c).Horizontal A)

local notation "v" => D.sub.hvec s c A 1
local notation "m" => Mix.moved s c D A
local notation "E" => D.sub.height s c

include h ha

omit [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
private theorem moved_eq (z) :
    m z = Real.exp (z.1.toAdd / 2) •
      ((D.heightRep s c).ρ z⁻¹ v : E).val := by
  rw [Mix.moved, h.action ha, Submodule.coe_smul_of_tower, Complex.coe_smul,
    scale, Real.exp_half]

omit [MeasurableSpace G] [BorelSpace G] [CompactSpace G] in
private theorem moved_continuous : Continuous m := by
  rw [funext (moved_eq h ha)]
  exact (show Continuous (fun z : TimeGroup G => Real.exp (z.1.toAdd / 2)) by fun_prop).smul
    (((D.heightAct s c).continuous_ρ v).comp continuous_inv).subtype_val

private theorem mean_inner (g : Profile G) (x : s.H) :
    ⟪x, (g.mean (D.heightRep s c) v : E).val⟫_ℝ =
      ∫ z, g z * ⟪x, m z⟫_ℝ ∂kappa G := by
  let F : E →L[ℝ] ℝ := (innerSL ℝ x).comp ((E).subtypeL.restrictScalars ℝ)
  change F _ = _
  rw [g.mean_apply, ← F.integral_comp_comm (g.mean_integrable ..)]
  apply integral_congr_ae
  refine .of_forall (fun z => ?_)
  dsimp only
  rw [map_smul F, Profile.signal_apply, moved_eq h ha, real_inner_smul_right,
    smul_eq_mul, mul_comm _ (g z), mul_assoc]
  rfl

end

variable [Division.Laws] [PencilExtension.{0}]

section

variable [R.NeutralTensor] [R.Coherent] {c c' : Bool}
  {D : R.wires.SubRightAct (TimeGroup G)} {U : R.wires.Sub}

local notation "E" => D.sub.height s c
local notation "s₀" => D.sub.scalar s c
local notation "s₁" => U.scalar s c'
local notation "v" => D.sub.hvec s c
local notation "u" => U.hvec s c'

private theorem fromUnary
    {g : Profile G} {J : AddMap (D.sub.horiz c).R (U.horiz c').R} {m b : ℝ}
    (hs : s.Valid) (hm : 0 < m)
    (j : (s₀).Dilates s₁ J (m * g.mass) (m * g.moment) b)
    (unary : 0 < g.mass → ∀ ⦃A : Diagram Unit (D.sub.horiz c).R.B⦄,
      (s₀).Horizontal A →
      (g.mass : ℂ) • (u (A.post J.bundleAF) 1).val =
        (g.mean (D.heightRep s c) (v A 1) : E).val) :
    SlotTransform D U c c' s J m b g := by
  have s' := D.sub.scalar_valid hs c
  have t' := U.scalar_valid hs c'
  have hor {d : Type} [Fintype d] {A : Diagram d (D.sub.horiz c).R.B}
      (ha : (s₀).Horizontal A) (hg : 0 < g.mass) :=
    j.horizontal t' ha (mul_pos hm hg)
  have f {d : Type} [Fintype d] {A : Diagram d (D.sub.horiz c).R.B}
      (ha : (s₀).Horizontal A) (x) :
      (g.mass : ℂ) • (u (A.post J.bundleAF) x).val =
        (g.mean (D.heightRep s c) (v A x) : E).val := by
    rcases g.mass_nonneg.eq_or_lt with h | h
    · rw [← h, Complex.ofReal_zero, zero_smul,
        Profile.mean_congr _ (q := 0) (g.mass_eq_zero_iff.mp h.symm), Profile.mean_zero]
      rfl
    refine GaussRat.denseRange_row.induction_on x ?_ (fun y => ?_)
    · exact isClosed_eq ((u _).continuous_of_finiteDimensional.subtype_val.const_smul _)
        (((g.mean _).continuous.comp (v A).continuous_of_finiteDimensional).subtype_val)
    · rw [← D.sub.hvec_row hs ha, ← U.hvec_row hs (hor ha h)]
      exact unary h (ha.subst s' (row y))
  exact
    { linear := j.linear
      rank := j.rank
      affine := j.affine
      horizontal := hor
      gram := fun ha hg x y => by
        apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hm.ne')
        simpa only [Complex.ofReal_mul,mul_assoc] using
          j.gram_map s' t' ha (mul_pos hm hg) x y
      vec := fun ha x => by
        rw [Diagram.post_map_seq, ← f ha]
        rcases g.mass_nonneg.eq_or_lt with h | h
        · simp only [← h, Complex.ofReal_zero, zero_smul]
        · rw [U.coe_hvec _ _ (hor ha h)]
      hvec := f }

end

variable [HeightAPI] [Mix.ExactKernelAPI] [Mix.KernelAPI]
  [OptimizationAPI] [SlotJetAPI]

public theorem HeightSlotAPI.of_kernel : HeightSlotAPI where
  transform {G} _ _ _ _ _ _ _ _ {R} _ {P L t l m}
      h {D} hd {s} hs {c c'} hf hle {U} ht w {g} hg := by
    subst D
    let D := m.D
    let J := (D.sub.stage c).jet (U.stage c') l m w 0 g
    let r := t.mult
    let b := (l.slots.slot w g).deg

    have hh := h.heightSetup hs c hf
    have info := h.slotJets.jetInfo w (h.slots.horiz c hf) ht hle hg
    have j := info.dilates s
    have hm := info.mult_pos

    refine fromUnary hs hm j ?_
    intro pos A ha
    let y := (U.hvec s c' (A.post J.bundleAF) 1).val

    refine ext_inner_left ℝ (fun x => ?_)
    refine closure_minimal ?_ (isClosed_eq (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)) (hs.dense x)
    rintro _ ⟨B,hb,rfl⟩

    let k := brank (A 0) * brank (B 0)
    let p := ⟪s.vec B 1,y⟫_ℝ
    let F z := ⟪s.vec B 1, Mix.moved s c D A z⟫_ℝ
    have cont : Continuous F := continuous_const.inner (moved_continuous hh ha)

    have ha' := j.horizontal (U.scalar_valid hs c') ha (mul_pos hm pos)
    simp only [Set.mem_ofPred_eq,id_eq]
    rw [Complex.coe_smul, real_inner_smul_right, mean_inner hh ha]
    refine cancel g r k b (Mix.solo A * brank (B 0)) (brank (A 0) * Mix.solo B)
      p F hm (mul_pos ha.pos hb.pos) cont (fun neg => ?_)

    obtain ⟨q⟩ := Mix.exists_test neg
    have moved z := Mix.split_via hs ha hb z (hh.similarity z) q
    have slot := Mix.split hs J A (ha.rank (D.sub.scalar_valid hs c)) ha' hb j.brank_map j.bdeg_map q

    apply EReal.coe_le_coe_iff.mp
    exact slot.2 ▸
      Mix.KernelAPI.upper h rfl hf hle ht q A.graph B.graph w hg
        (((continuous_scale.mul continuous_const).add continuous_const).add
          (continuous_const.mul cont))
        k (fun z => (moved z).1) (fun z _ => (moved z).2.le) slot.1

end OAI.NumberTheory.Langlands.FundamentalCurve
