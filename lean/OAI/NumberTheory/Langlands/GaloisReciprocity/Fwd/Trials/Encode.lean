module

public import OAI.NumberTheory.Langlands.PMeter.Read
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Trials.Normals
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.TrialsAPI

/-!
# Complex trials from coupled real samples

Variant of the manuscript's empirical-trial concentration. Instead of joint Gaussian
law of both sequences we need it just for corresponding sums of components
(see `Samples.Coupling`). Empirical error control by polarization.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open ProbabilityTheory
open scoped NNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

namespace Trials

open Samples
open scoped ComplexConjugate

abbrev Index := ℕ × Bool
abbrev Raw := Index → ℝ

def encode (x : Raw) : Trial := fun i =>
  ((x (i,false) : ℂ) - Complex.I * x (i,true)) / 2

@[fun_prop] theorem encode_meas : Measurable encode := by unfold encode; fun_prop

def σ : Measure Trial := (iid Index 2).map encode

instance : IsProbabilityMeasure σ :=
  (Measure.isProbabilityMeasure_map_iff encode_meas.aemeasurable).mpr inferInstance

theorem second (i : ℕ) : ∫ x, ‖x i‖^2 ∂σ = 1 := by
  rw [σ, integral_map encode_meas.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  have e (x) : ‖encode x i‖^2 = (x (i,false)^2 + x (i,true)^2) / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [encode]
    ring
  simp_rw [e]
  rw [integral_div, integral_add (memLp_normal (eval_iid _)).integrable_sq
    (memLp_normal (eval_iid _)).integrable_sq, second_normal (eval_iid _),
    second_normal (eval_iid _)]
  norm_num

def cross (ρ : ℂ) (p q : Bool) : ℝ :=
  2 * (conj (phase p) * phase q * ρ).re

def mixVar (ρ : ℂ) (p q : Bool) : ℝ :=
  4 + 2 * cross ρ p q

variable {ρ : ℂ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → Raw}

theorem mixVar_mem (h : ‖ρ‖ ≤ 1) (p q) : mixVar ρ p q ∈ Icc (0 : ℝ) 8 := by
  have hphase (p) : ‖phase p‖ = 1 := by cases p <;> simp [phase]
  have habs : |(conj (phase p) * phase q * ρ).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (by simpa [norm_mul, hphase])
  obtain ⟨_, _⟩ := abs_le.mp habs
  unfold mixVar cross
  constructor <;> linarith

structure Mixed (μ : Measure Ω) (X Y : Ω → Raw) (ρ : ℂ) : Prop where
  left : MeasurePreserving X μ (iid Index 2)
  right : MeasurePreserving Y μ (iid Index 2)
  sum (p q : Bool) : MeasurePreserving (fun w i => X w (i,p) + Y w (i,q))
    μ (iid ℕ (mixVar ρ p q).toNNReal)

variable [IsFiniteMeasure μ]

theorem Mixed.product (hm : Mixed μ X Y ρ) (h : ‖ρ‖ ≤ 1) (p q) :
    Calibre μ (fun w i => (X w (i,p) : ℂ) * Y w (i,q)) (cross ρ p q) 6 := by
  have sub (p : Bool) : MeasurePreserving (fun x i => x (i,p)) (iid Index 2) (iid ℕ 2) :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj
      (f := fun i => (i,p)) fun _ _ e => (Prod.mk.inj e).1⟩
  have hx := Calibre.square ((sub p).comp hm.left)
  have hy := Calibre.square ((sub q).comp hm.right)
  have hs := Calibre.square (hm.sum p q)
  obtain ⟨hv,hv'⟩ := mixVar_mem h p q
  rw [Real.coe_toNNReal _ hv] at hs
  have hall := (((hs.widen hv').sub hx).sub hy).scale (1/2)
  convert hall using 1
  · ext1 w
    ext1 i
    simp
    ring
  · simp [mixVar]
    ring
  · norm_num

def products (xy : Trial × Trial) (i : ℕ) : ℂ := conj (xy.1 i) * xy.2 i

theorem Mixed.calibre (hm : Mixed μ X Y ρ) (h : ‖ρ‖ ≤ 1) :
    Calibre (μ.map fun w => (encode (X w), encode (Y w))) products ρ 6 := by
  refine Calibre.map ?_
    ((encode_meas.comp hm.left.measurable).prodMk (encode_meas.comp hm.right.measurable))
    (by unfold products; fun_prop)
  have hd := (hm.product h false false).add (hm.product h true true)
  have ho := (hm.product h true false).sub (hm.product h false true)
  convert (hd.add (ho.scale Complex.I)).scale (1/4) using 1
  · funext w i
    apply Complex.ext <;> simp [products, encode, map_ofNat] <;> ring
  · apply Complex.ext <;> norm_num [cross, phase] <;> ring
  · norm_num

open ArithmeticIntersections

theorem calibrated {R : Arith} {P : PrimePlaces R} {L : ℝ}
    {s : Signal} {t : SlotTape R L Trial}
    (h : ∀ {p j B C r}, t.Reads s.good p j B C r →
      Calibre (t.lensPair P p r B C).law products (s.rho p j) 6) :
    t.Calibrated P s where
  moment hr := (h hr).mean
  accurate ε hε := by
    have ht : Tendsto (fun n => 6 * err 1 n) atTop (𝓝 0) := by
      simpa using (err_limit 1).const_mul 6
    filter_upwards [ht.eventually (ge_mem_nhds (mul_pos hε hε))] with n hn p j B C r hr
    simpa [residual, empirical, products, div_eq_inv_mul] using (h hr).accurate hε hn

end Trials
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
