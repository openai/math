module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Band
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sunny
public import OAI.GroupTheory.Langlands.CompactGroupFejer

/-!
# Fejer cell frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open GroupTheory.Langlands

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


variable (k : FejerKernel L.H)

def glass : Film L := Film.ofSignal (compactSignal k.poly.continuous)

lemma glass_eq (x) : glass k x = k.density x := rfl

def prism : Frame L := port (glass k)

lemma prism_coe (a : L.A) : prism k a = ((L.r * k.density (L.q a) : ℝ) : ℂ) := by
  simp [prism,glass_eq]

lemma prism_blank {x} (hx : x ∉ L.A) : prism k x = 0 := by
  rw [prism,port_coe,Lab.port_blank _ hx]

lemma Sunny.port {f : Film L} (h : Sunny f) : Sunny (port f) := by
  intro x
  rw [port_coe]
  induction x using Lab.byAdmission with
  | yes a =>
    rw [Lab.port_coe]
    exact mul_nonneg ⟨L.pos.le,rfl⟩ (h _)
  | no x hx => rw [Lab.port_blank _ hx]

lemma sunny_glass : Sunny (glass k) := fun _ => ⟨k.nonneg _,rfl⟩

lemma sunny_prism : Sunny (prism k) := (sunny_glass k).port

lemma mean_glass : mean (glass k) = 1 := by
  simp only [Film.mean_def,glass_eq,integral_complex_ofReal,k.prob,Complex.ofReal_one]

lemma mean_prism : mean (prism k) = 1 := by rw [prism,mean_port,mean_glass]

lemma Trig.e (i : Mode L) : Trig i.e := single i.facet_e

lemma Trig.white : Trig (Frame.white L) := e .scalar

lemma Trig.blank : Trig (Frame.blank L) := by
  rcases L.one_le.eq_or_lt with h|h
  · rw [Frame.blank_zero h.symm]; exact .zero
  · exact e (.blank h)

lemma Trig.port_white : Trig (port (Film.white L)) := by
  simpa [Frame.blank] using (blank (L := L)).add white

lemma Trig.port_e (X : UDual L.H) : Trig (port (Film.poly X 1)) := by
  by_cases h : X = 1
  · rw [h,Film.one_poly]
    exact port_white
  · exact e (.wave X h)

lemma glass_sum :
    glass k = ∑ X ∈ k.indices, (k.weight X : ℂ) • Film.poly X 1 := by
  apply Reading.ext; intro x
  simp only [glass_eq,coe_sum,coe_smul,Finset.sum_apply,Pi.smul_apply,
    Film.coe_poly,UDual.poly_one_apply,smul_eq_mul,k.expansion,mul_assoc]

lemma prism_sum :
    prism k = ∑ X ∈ k.indices, (k.weight X : ℂ) • port (Film.poly X 1) := by
  rw [prism,glass_sum,map_sum]
  simp only [map_smul]

lemma trig_prism : Trig (prism k) := by
  rw [prism_sum]
  exact .sum fun _ _ => (Trig.port_e _).smul _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
