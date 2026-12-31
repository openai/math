module

import Mathlib.Analysis.Convex.Cone.Extension

public import OAI.NumberTheory.Langlands.LatticeModifications.Integrity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Mean pressure, the expectation statistic

Including possibly nonmeasurable choices. Under any probability
distribution on a parameter space mapping to evaluations, take
upper expectation by integrable majorants.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Statistic

open MeasureTheory

variable {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ]
    {X : Type*} (x : Y → X)

/-- Upper expectation functional. -/
def cost (f : X → ℝ) :=
  {p : ℝ | ∃ g : Y → ℝ, Integrable g μ ∧ f ∘ x ≤ g ∧ p = ∫ y, g y ∂μ}

lemma cost_bdd {f : X → ℝ} (hf : Boxed f) :
    BddBelow (cost μ x f) ∧ (cost μ x f).Nonempty := by
  obtain ⟨a,b,h⟩ := hf
  constructor
  · refine ⟨∫ _ : Y, a ∂μ, ?_⟩
    rintro _ ⟨g,hg,e,rfl⟩
    exact integral_mono (integrable_const _) hg fun y =>
      (h (x y)).1.trans (e y)
  · exact ⟨_,fun _ => b,integrable_const _,fun y => (h (x y)).2,rfl⟩

omit [IsProbabilityMeasure μ] in
lemma cost_exact {f : X → ℝ} (hf : Integrable (fun y => f (x y)) μ) :
    sInf (cost μ x f) = ∫ y, f (x y) ∂μ := by
  refine IsLeast.csInf_eq ⟨⟨_,hf,le_rfl,rfl⟩,?_⟩
  rintro _ ⟨g,hg,e,rfl⟩
  exact integral_mono hf hg e

lemma cost_scale {f g : X → ℝ} {c : ℝ} (hf : Boxed f) (hg : Boxed g)
    (hc : 0 < c) (h : ∀ x, f x ≤ c * g x) :
    sInf (cost μ x f) ≤ c * sInf (cost μ x g) := by
  refine (div_le_iff₀' hc).mp (le_csInf (cost_bdd μ x hg).2 ?_)
  rintro _ ⟨k,hk,ge,rfl⟩
  exact (div_le_iff₀' hc).mpr (csInf_le (cost_bdd μ x hf).1
    ⟨_,hk.const_mul c,fun y =>
      (h _).trans (mul_le_mul_of_nonneg_left (ge y) hc.le),(integral_const_mul _ _).symm⟩)

/-- A mean statistic without measurability requirements.
The parameter space may be different from the space of evaluations.
-/
def upper : Statistic X where
  mean f := sInf (cost μ x f)
  zero := by
    simpa using cost_exact μ x (f := fun _ => 0) (integrable_const _)
  sub_le {f g c} hf hg h := by
    rw [sub_le_comm]
    refine le_csInf (cost_bdd μ x hg).2 ?_
    rintro _ ⟨k,hk,ge,rfl⟩
    rw [sub_le_iff_le_add]
    refine csInf_le (cost_bdd μ x hf).1
      ⟨fun y => k y + c,hk.add (integrable_const _),fun y =>
        (sub_le_iff_le_add'.mp (h _)).trans (add_le_add_left (ge y) _),?_⟩
    rw [integral_add hk (integrable_const _)]
    simp
  scale {f c} hf hc := by
    rcases hc.eq_or_lt with eq | pos
    · subst c
      simp only [zero_mul]
      simpa using cost_exact μ x (f := fun _ => 0) (integrable_const _)
    have hg : Boxed (fun x => c * f x) := by
      obtain ⟨a,b,h⟩ := hf
      exact ⟨_,_,fun y => ⟨mul_le_mul_of_nonneg_left (h y).1 hc,
        mul_le_mul_of_nonneg_left (h y).2 hc⟩⟩
    refine (cost_scale μ x hg hf pos fun _ => le_rfl).antisymm ?_
    rw [← le_inv_mul_iff₀ pos]
    exact cost_scale μ x hf hg (inv_pos.mpr pos) fun y => by
      rw [inv_mul_cancel_left₀ pos.ne']

lemma upper_eq {f : X → ℝ} (hf : Integrable (fun y => f (x y)) μ) :
    (upper μ x).mean f = ∫ y, f (x y) ∂μ :=
  cost_exact μ x hf

lemma upper_fair : (upper μ x).Fair := by
  intro f g hf hg
  change sInf (cost μ x (f+g)) ≤ sInf (cost μ x f) + sInf (cost μ x g)
  rw [← sub_le_iff_le_add]
  refine le_csInf (cost_bdd μ x hf).2 ?_
  rintro _ ⟨h,hh,hf',rfl⟩
  rw [sub_le_comm]
  refine le_csInf (cost_bdd μ x hg).2 ?_
  rintro _ ⟨k,hk,hg',rfl⟩
  rw [sub_le_iff_le_add']
  exact csInf_le (cost_bdd μ x (hf.add hg)).1
    ⟨fun y => h y + k y,hh.add hk,fun y => add_le_add (hf' y) (hg' y),
      (integral_add hh hk).symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Statistic

namespace OAI.NumberTheory.Langlands.LatticeModifications
open MeasureTheory

lemma Boxed.zero {X : Type*} : Boxed (0 : X → ℝ) :=
  ⟨0,0,fun _ => ⟨le_rfl,le_rfl⟩⟩

lemma Boxed.neg {X : Type*} {f : X → ℝ} (h : Boxed f) : Boxed (-f) :=
  let ⟨a,b,h⟩ := h
  ⟨-b,-a,fun x => ⟨neg_le_neg (h x).2,neg_le_neg (h x).1⟩⟩

namespace Statistic

variable {X : Type*}

private def boundedSpace (X : Type*) : Submodule ℝ (X → ℝ) where
  carrier := {f | Boxed f}
  zero_mem' := Boxed.zero
  add_mem' := Boxed.add
  smul_mem' c _ h := by
    rcases le_total 0 c with hc | hc
    · exact Boxed.mul h hc
    · simpa [← smul_eq_mul, Pi.smul_def, Pi.neg_def] using (Boxed.mul h (neg_nonneg.mpr hc)).neg

def Additive (m : Statistic X) :=
  ∀ {f g}, Boxed f → Boxed g → m.mean (f+g) = m.mean f + m.mean g

lemma Additive.fair {m : Statistic X} (h : m.Additive) : m.Fair :=
  fun hf hg => (h hf hg).le

theorem exists_additive_le (m : Statistic X) (hm : m.Fair) :
    ∃ L : Statistic X, L.Additive ∧
      ∀ f, Boxed f → L.mean f ∈ Set.Icc (-m.mean (-f)) (m.mean f) := by
  classical
  let S := boundedSpace X
  obtain ⟨g,-,hg⟩ := exists_extension_of_le_sublinear ⟨⊥,0⟩ (fun x : S => m.mean x)
    (fun c hc x => m.scale x.prop hc.le)
    (fun x y => hm x.prop y.prop)
    (by
      intro x
      change 0 ≤ m.mean x.val.val
      have eq : x.val = 0 := x.prop
      rw [eq]
      exact m.zero.ge)
  let L (f : X → ℝ) : ℝ := if h : Boxed f then g ⟨f,h⟩ else 0
  have Lg {f} (h : Boxed f) : L f = g ⟨f,h⟩ := dite_eq_left h
  let s : Statistic X :=
    { mean := L
      zero := (Lg Boxed.zero).trans (map_zero g)
      scale := by
        intro f c hf hc
        rw [Lg (hf.mul hc), Lg hf]
        exact map_smul g c (⟨f,hf⟩ : S)
      sub_le := by
        intro f k c hf hk h
        rw [Lg hf, Lg hk, ← map_sub]
        apply (hg _).trans
        have hh := m.sub_le (c := c) (hf.add hk.neg) (g := fun _ => 0) Boxed.zero
          (fun x => by simpa only [Pi.add_apply,Pi.neg_apply,← sub_eq_add_neg,sub_zero] using h x)
        rw [m.zero, sub_zero] at hh
        exact hh }
  refine ⟨s, ?_, ?_⟩
  · intro f k hf hk
    change L _ = L f + L k
    rw [Lg (hf.add hk), Lg hf, Lg hk]
    exact map_add g (⟨f,hf⟩ : S) ⟨k,hk⟩
  · intro f hf
    change L f ∈ _
    rw [Lg hf]
    exact ⟨by rw [neg_le, ← map_neg]; exact hg _, hg _⟩

/-- A (*finitely* additive on bounded functions) mean which genuinely
extends the expected-value functional, usable e.g. with nonmeasurable
sample choices. -/
theorem exists_extension {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (x : Y → X) :
    ∃ m : Statistic X, m.Additive ∧
      ∀ f, Boxed f → Integrable (fun y => f (x y)) μ →
        m.mean f = ∫ y, f (x y) ∂μ := by
  obtain ⟨m,add,b⟩ := exists_additive_le _ (upper_fair μ x)
  refine ⟨m,add,fun f hf hi => ?_⟩
  have h := b f hf
  rw [upper_eq μ x hi, upper_eq μ x (f := -f) hi.neg] at h
  simp only [Pi.neg_apply,integral_neg,neg_neg] at h
  exact h.2.antisymm h.1

end Statistic
end OAI.NumberTheory.Langlands.LatticeModifications
