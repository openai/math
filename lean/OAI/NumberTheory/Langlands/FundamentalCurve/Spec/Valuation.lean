module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.FramePair
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Condition
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Energy
import OAI.NumberTheory.Langlands.ED.Diagram.Boxing.BoxPrice
import OAI.NumberTheory.Langlands.ED.Diagram.Sesqui
import OAI.NumberTheory.Langlands.ED.Diagram.Paints.Charge
import OAI.NumberTheory.Langlands.ED.Diagram.Paints.Measure
import OAI.NumberTheory.Langlands.CocycleCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Densities for charge and price
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections ED Arith _root_.MeasureTheory
open scoped Ac

attribute [local instance] rankCC

variable [Division] {d d' : Type} [Fintype d] [Fintype d']
  {R : Arith} {P : R.B} {s : Scalar R}
  {Y Y' G : Type} [MeasurableSpace Y] [MeasurableSpace Y'] [MeasurableSpace G]

open Filter
open scoped InnerProductSpace

structure Valuation (s : Scalar R) (A : Diagram d R.B) (m : Label (A 0) Y) where
  valid : s.Valid
  full : s.Horizontal A
  paints : A.Paints m
  vec : Y → (d → ℂ) →ₗ[ℂ] s.H
  dprice : (d → ℂ) → Y → ℝ
  memLp x : MemLp (fun y => vec y x) 2 m.law
  charge (x) {E} (he : MeasurableSet E) :
    A.charge s m x E = ∫ y in E, vec y x ∂m.law
  dp x : Integrable (dprice x) m.law
  price (x) {E} (he : MeasurableSet E) :
    (A.price m x x E).re = ∫ y in E, dprice x y ∂m.law


variable {A : Diagram d R.B} {m : Label (A 0) Y}
  {B : Diagram d' R.B} {n : Label (B 0) Y'}

abbrev heightInner (s : Scalar R) : InnerProductSpace ℝ s.H :=
  InnerProductSpace.complexToReal

attribute [local instance] heightInner

namespace Valuation

variable (v : Valuation s A m) (w : Valuation s B n)

include v in
theorem prob : IsProbabilityMeasure m.law := by
  apply Meter.law_prob
  simp
  exact v.full.pos

theorem integrable (x) : Integrable (fun y => v.vec y x) m.law :=
  (v.memLp x).integrable (by norm_num)

variable [R.Full] [Division.Laws] [PencilExtension.{0}]

theorem energy (hs : s.Valid) (ha : s.Horizontal A) (p : A.Paints m) (x) :
    EnergyBound m.law (A.charge s m x) (fun E => (A.price m x x E).re) where
  v_union h k d := p.charge_union ha hs h k d x
  p_union h k d := by rw [p.price_union (ha.family hs) h k d]; rfl
  nonneg _ := (p.price_nonneg (ha.family hs) x _).1
  bound h := p.charge_bound ha hs h x


theorem exists_valuation (hs : s.Valid) (ha : s.Horizontal A) (p : A.Paints m) :
    Nonempty (Valuation s A m) := by
  have cost x : ∃ f, Integrable f m.law ∧
      ∀ E, MeasurableSet E → (A.price m x x E).re = ∫ y in E, f y ∂m.law := by
    obtain ⟨μ,_,hac,eq⟩ := p.exists_measure (ha.family hs) x
    exact ⟨_, integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top μ _)),
      fun E he => (eq he).symm.trans (Measure.setIntegral_toReal_rnDeriv hac E).symm⟩
  choose f hi hf using cost
  let b := Pi.basisFun ℂ d
  choose g hg eq using fun i => (energy hs ha p (b i)).density
  refine ⟨hs, ha, p, fun y => b.constr ℂ (fun i => g i y), f, ?_, ?_, hi, fun x => hf x _⟩
  · intro x
    simp only [Module.Basis.constr_apply_fintype]
    exact memLp_finsetSum _ fun i _ => (hg i).const_smul _
  · intro x E he
    simp only [Module.Basis.constr_apply_fintype]
    rw [integral_finsetSum]
    swap
    · exact fun i _ => (((hg i).const_smul _).integrable (by norm_num)).integrableOn
    simp_rw [integral_smul, fun i => (eq i E he).1]
    let L : (d → ℂ) →ₗ[ℂ] s.H := m.law.real E • s.vec (A.slice m E)
    change L x = ∑ i, b.equivFun x i • L (b i)
    simp_rw [← map_smul, ← map_sum, b.sum_equivFun]


theorem bound (x) : (fun y => ‖v.vec y x‖ ^ 2) ≤ᵐ[m.law] v.dprice x := by
  obtain ⟨f,hf,eq⟩ := (energy v.valid v.full v.paints x).density
  have e := Integrable.ae_eq_of_forall_setIntegral_eq _ _ (v.integrable x)
    (hf.integrable (by norm_num)) (fun E he _ =>
      (v.charge x he).symm.trans (eq E he).1.symm)
  apply ae_le_of_forall_setIntegral_le (integrable_sq (v.memLp x)) (v.dp x)
  intro E he _
  rw [← v.price x he]
  exact le_trans (integral_congr_ae (ae_restrict_of_ae
    (e.fun_comp (fun z => ‖z‖ ^ 2)))).le (eq E he).2

theorem norm_sq (x) :
    (∫ y, ‖v.vec y x‖ ^ 2 ∂m.law) ≤ (A.price m x x Set.univ).re := by
  rw [v.price x MeasurableSet.univ, setIntegral_univ]
  exact integral_mono_ae (integrable_sq (v.memLp x)) (v.dp x) (v.bound x)


variable [StandardBorelSpace Y] [StandardBorelSpace Y']

local notation "μ" => m.law.prod n.law
local notation "P" => pairPrice s A B (m.pair n)

include v w in
open Diagram Boxing in
private theorem by_rectangle {f} (hf : Integrable f μ) (x y)
    (hr : ∀ (F G), MeasurableSet F → MeasurableSet G →
      ∀ (X : Diagram (d ⊕ d') R.B) (k : Label (X 0) (Y × Y')),
      Quote s k m n (F ×ˢ G) F G →
      (X.price k x y (F ×ˢ G)).re = ∫ z in F ×ˢ G, f z ∂μ) (E) (he : MeasurableSet E) :
    (P x y E).re = ∫ z in E, f z ∂μ := by
  have b := v.full.product_cross v.valid w.full
  have hx := (v.full.cross v.valid w.full).family v.valid
  let i := b.splitting
  have p := paint_pair i hx v.paints w.paints
  have hi := integral_pair i p
  unfold pairPrice
  dsimp only
  rw [dite_eq_left b]
  apply price_extend hx p hf isPiSystem_prod _ generateFrom_prod _ E he
  · exact ⟨_, MeasurableSet.univ, _, MeasurableSet.univ, Set.univ_prod_univ⟩
  · rintro _ ⟨F,hF,G,hG,rfl⟩
    apply hr _ _ hF hG
    apply Rectangle.quote (i := i) _ v.full w.full hx p v.paints w.paints
      (MeasurableSet.prod hF hG) hF hG

    unfold Rectangle
    rw [← project_zero v.paints hF, ← project_zero w.paints hG,
      ← (integral_proj v.paints).project_pair (integral_proj w.paints) hF hG]
    exact test_sq i hi (MeasurableSet.prod hF hG)


include v w

theorem left (x) (E) (he : MeasurableSet E) :
    (P (leftRow x) (leftRow x) E).re = ∫ z in E, v.dprice x z.1 ∂μ := by
  apply by_rectangle v w ((v.dp x).comp_fst _) _ _ _ E he
  intro F G hF hG X k h
  rw [h.price_left, ← Measure.prod_restrict, integral_fun_fst, ← v.price x hF]
  simp [Complex.real_smul]

theorem right (y) (E) (he : MeasurableSet E) :
    (P (rightRow y) (rightRow y) E).re = ∫ z in E, w.dprice y z.2 ∂μ := by
  apply by_rectangle v w ((w.dp y).comp_snd _) _ _ _ E he
  intro F G hF hG X k h
  rw [h.price_right, ← Measure.prod_restrict, integral_fun_snd, ← w.price y hG]
  simp [Complex.real_smul]

theorem mixed (x y) (E) (he : MeasurableSet E) :
    (P (leftRow x) (rightRow y) E).re =
    ∫ z in E, ⟪v.vec z.1 x, w.vec z.2 y⟫_ℝ ∂μ := by
  apply by_rectangle v w (integrable_inner ((v.memLp x).comp_fst _)
    ((w.memLp y).comp_snd _)) _ _ _ E he
  intro F G hF hG X k h
  rw [h.price_cross, ← Measure.prod_restrict, v.charge x hF, w.charge y hG]
  change ⟪∫ y' in G, w.vec y' y ∂n.law, ∫ x' in F, v.vec x' x ∂m.law⟫_ℝ = _
  rw [real_inner_comm]
  exact (integral_prod_bilin (𝕜 := ℝ) (innerSL ℝ)
    (v.integrable x).integrableOn (w.integrable y).integrableOn).symm


open Diagram

omit [StandardBorelSpace Y] [StandardBorelSpace Y'] in
theorem price_scale (z E) (c : ℝ) :
    (P ((c : ℂ) • z) ((c : ℂ) • z) E).re = c ^ 2 * (P z z E).re := by
  have b := v.full.product_cross v.valid w.full
  have hx := (v.full.cross v.valid w.full).family v.valid
  unfold pairPrice
  dsimp only
  rw [dite_eq_left b, dite_eq_left b, price_smul_left hx, price_smul_right hx]
  simp [sq, mul_assoc]

omit [StandardBorelSpace Y] [StandardBorelSpace Y'] in
theorem price_add (x y E) :
    (P (x + y) (x + y) E).re =
      (P x x E).re + (P y y E).re + 2 * (P x y E).re := by
  have b := v.full.product_cross v.valid w.full
  have hx := (v.full.cross v.valid w.full).family v.valid
  unfold pairPrice
  dsimp only
  simp only [dite_eq_left b, price_add_left hx, price_add_right hx, Complex.add_re]
  rw [← conj_price hx _ _ x y, Complex.conj_re]; ring


theorem lower (x y) (E) (he : MeasurableSet E) :
    (∫ z in E, v.dprice x z.1 - ‖v.vec z.1 x‖ ^ 2 +
        ‖v.vec z.1 x + w.vec z.2 y‖ ^ 2 ∂μ) ≤
    (P (leftRow x + rightRow y) (leftRow x + rightRow y) E).re := by
  have h₁ := (v.dp x).comp_fst n.law
  have h₂ := (w.dp y).comp_snd m.law
  have h := (v.memLp x).comp_fst n.law
  have k := (w.memLp y).comp_snd m.law
  have h₃ := (integrable_inner h k).const_mul 2
  rw [v.price_add w, v.left w _ _ he, v.right w _ _ he, v.mixed w _ _ _ he,
    ← integral_const_mul, ← integral_add h₁.integrableOn h₂.integrableOn]
  refine le_trans ?_ (integral_add (h₁.add h₂).integrableOn h₃.integrableOn).le
  apply integral_mono_ae ((h₁.sub (integrable_sq h)).add
    (integrable_sq (h.add k))).integrableOn (((h₁.add h₂).add h₃).integrableOn)
  apply ae_restrict_of_ae
  let := v.prob
  filter_upwards [(measurePreserving_snd («μ» := m.law)).quasiMeasurePreserving.ae (w.bound y)]
    with z hz
  simp only [Pi.add_apply, Pi.sub_apply, norm_add_sq_real]
  linarith

end Valuation

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec

