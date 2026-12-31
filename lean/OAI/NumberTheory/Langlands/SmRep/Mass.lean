module

public import OAI.NumberTheory.Langlands.SmRep.Modulus
public import OAI.NumberTheory.Langlands.SmRep.InductionBasic
public import OAI.NumberTheory.Langlands.SmRep.Twists
public import OAI.NumberTheory.Langlands.HaarTransform

/-!
# Densities and total mass

We package the measure-dependent part of duality of compact induction as a
positive invariant functional on densities; construct it from quotient Haar.

-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

open MeasureTheory.Langlands

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open _root_.Topology _root_.MeasureTheory MeasureTheory.Measure

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

abbrev densities (f : H →ₜ* G) : SmRep G := (char (relMod f)).cind f

variable {f : H →ₜ* G}

def densEval (f : H →ₜ* G) (g : G) : densities f →ₗ[ℂ] ℂ := (char (relMod f)).evalCind f g

lemma densEval_mul (d : densities f) (h : H) (g : G) :
    densEval f (f h * g) d = (relMod f h : ℂ) * densEval f g d :=
  evalCind_mul _ _ _ _ _

lemma densEval_ρ (d : densities f) (g x : G) :
    densEval f x ((densities f).ρ g d) = densEval f (x * g) d := rfl

lemma dens_ext {d d' : densities f} (h : ∀ g, densEval f g d = densEval f g d') :
    d = d' := ext_cind _ _ h

/-- Strictly positive invariant measure on densities. -/
structure Mass (f : H →ₜ* G) where
  val : densities f →ₗ[ℂ] ℂ
  invariant (g : G) (d) : val ((densities f).ρ g d) = val d
  real {d} : (∀ g, (densEval f g d).im = 0) → (val d).im = 0
  pos {d} : (∀ g, 0 ≤ (densEval f g d).re) →
    (∃ g, 0 < (densEval f g d).re) → 0 < (val d).re

def densFn (d : densities f) (g : G) : ℂ := modulus G g * densEval f g d

lemma continuous_densFn (d : densities f) : Continuous (densFn d) := by
  have hc : IsLocallyConstant (fun g => densEval f g d) :=
    locallyConstant_cind _ _ d
  exact (Units.continuous_val.comp (modulus G).continuous).mul hc.continuous

lemma qEquivariant_densFn (d : densities f) : QEquivariant f.toMonoidHom (densFn d) := by
  intro h g
  change modulus G (f h * g) * densEval f (f h * g) d =
    (modulus H h : ℂ) * ((modulus G g : ℂ) * densEval f g d)
  rw [map_mul, densEval_mul, relMod_apply, Units.val_mul, Units.val_div_eq_div_val]
  field_simp

section

variable [T2Space G] [SecondCountableTopology G] [SecondCountableTopology H]
variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
variable {dg μ : Measure G} {dh : Measure H} [IsHaarMeasure dg] [IsHaarMeasure dh]

lemma integrable_densFn (h : IsQHaar f.toMonoidHom dh dg μ) (d : densities f) :
    Integrable (densFn d) μ := by
  obtain ⟨C, hC, hd⟩ := compact_cind _ _ d
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn (continuous_densFn d).continuousOn
  refine h.integrable_of_compact f.continuous (continuous_densFn d).aestronglyMeasurable
    (qEquivariant_densFn d) hC ?_ hM
  intro g hg
  obtain ⟨y, x, hx, rfl⟩ := hd g (fun he => hg (by
    unfold densFn
    rw [show densEval f g d = 0 from he, mul_zero]))
  exact ⟨_, ⟨y, rfl⟩, _, hx, rfl⟩

lemma invariant_densFn (hf : IsClosedEmbedding f) (h : IsQHaar f.toMonoidHom dh dg μ)
    (d : densities f) (x : G) :
    ∫ g, densFn ((densities f).ρ x d) g ∂μ = ∫ g, densFn d g ∂μ := by
  apply mul_left_cancel₀ (modulus G x).ne_zero
  rw [← integral_const_mul, ← integral_const_mul]
  calc
    _ = ∫ g, densFn d (g * x) ∂μ := by
      simp only [densFn, map_mul, Units.val_mul, densEval_ρ]
      simp_rw [mul_comm (modulus G _ : ℂ) (modulus G x : ℂ), mul_assoc]
    _ = _ := (h.right hf (continuous_densFn d).stronglyMeasurable
      (qEquivariant_densFn d) x).integral_eq

lemma positive_densFn (hf : IsClosedEmbedding f) (h : IsQHaar f.toMonoidHom dh dg μ)
    (d : densities f) (hn : ∀ g, 0 ≤ (densEval f g d).re) (hp : ∃ g, 0 < (densEval f g d).re) :
    0 < (∫ g, densFn d g ∂μ).re := by
  have h' := isQHaar_qHaar (i := f.toMonoidHom) hf dh dg
  rw [(h.unique h' hf (continuous_densFn d).stronglyMeasurable
    (qEquivariant_densFn d)).integral_eq]
  have := qHaar_openPos (i := f.toMonoidHom) hf dh dg
  let ν := qHaar f.toMonoidHom dh dg
  change 0 < RCLike.re (∫ g, densFn d g ∂ν)
  rw [← integral_re (integrable_densFn h' d)]
  have he g : (densFn d g).re = (modularCharacter g : ℝ) * (densEval f g d).re := by
    rw [densFn, modulus_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
  obtain ⟨x, hx⟩ := hp
  refine integral_pos_of_integrable_nonneg_nonzero (x := x)
    (Complex.continuous_re.comp (continuous_densFn d)) (integrable_densFn h' d).re ?_ ?_
  · intro g
    change 0 ≤ (densFn d g).re
    rw [he]
    exact mul_nonneg (modularCharacter g).coe_nonneg (hn g)
  · change (densFn d x).re ≠ 0
    rw [he]
    exact (mul_pos (NNReal.coe_pos.mpr (modularCharacter_pos x)) hx).ne'

def Mass.ofMeasure (hf : IsClosedEmbedding f) (h : IsQHaar f.toMonoidHom dh dg μ) :
    Mass f where
  val :=
    { toFun := fun d => ∫ g, densFn d g ∂μ
      map_add' := by
        intro d e
        rw [← integral_add (integrable_densFn h d) (integrable_densFn h e)]
        simp_rw [densFn, map_add, mul_add]
      map_smul' := by
        intro r d
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        simp_rw [densFn, map_smul, smul_eq_mul, mul_left_comm _ r] }
  invariant g d := invariant_densFn hf h d g
  real := by
    intro d hd
    change RCLike.im (∫ g, densFn d g ∂μ) = 0
    rw [← integral_im (integrable_densFn h d)]
    change ∫ g, (densFn d g).im ∂μ = 0
    simp_rw [densFn, modulus_apply, Complex.mul_im, Complex.ofReal_im, hd, mul_zero, zero_mul,
      add_zero]
    exact integral_zero _ _
  pos := positive_densFn hf h _

lemma Mass.val_ofMeasure (hf : IsClosedEmbedding f) (h : IsQHaar f.toMonoidHom dh dg μ)
    (d : densities f) :
    (Mass.ofMeasure hf h).val d = ∫ g, densFn d g ∂μ := rfl

end

lemma Mass.nonempty [T2Space G] [SecondCountableTopology G] (hf : IsClosedEmbedding f) :
    Nonempty (Mass f) := by
  borelize G H
  have := hf.isInducing.secondCountableTopology
  exact ⟨.ofMeasure hf (isQHaar_qHaar hf haar haar)⟩

end OAI.NumberTheory.Langlands.SmRep
