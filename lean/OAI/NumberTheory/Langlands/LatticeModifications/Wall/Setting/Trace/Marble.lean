module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Tracer
public import OAI.NumberTheory.Langlands.Plaques.WeightAction
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Mean of a plaque weight on a mask

A balanced trace on the setting gives bounded linear means on
plaque weights, also with restriction by a clopen mask; the restricted
mean is invariant by the stabilizer of the mask.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Trace

open Plaques

variable {R : Roster} {D : Setting R}
local notation "X" => LocallyConstant D.Stone ℝ
local notation "B" => BFun D.D
local notation "diag" => D.plaques.diagram

local instance : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ ℂ _
local instance : IsScalarTower ℝ ℂ B := by
  constructor
  intro a b x
  change ((a : ℂ) * b) • x = (a : ℂ) • b • x
  rw [mul_smul]

def Extends (x : B) (f : X) : Prop :=
  ∀ d, f (diag d) = (x d).re

lemma Extends.unique {x : B} {f g : X} (hf : Extends x f) (hg : Extends x g) :
    f = g :=
  LocallyConstant.ext (D.plaques.denseRange_diagram.induction_on
    · (isClosed_eq f.continuous g.continuous) (fun d => (hf d).trans (hg d).symm))

lemma Extends.add {x y : B} {f g : X} (hf : Extends x f) (hg : Extends y g) :
    Extends (x+y) (f+g) := by
  intro d
  change f _ + g _ = _
  rw [hf,hg]
  rfl

lemma Extends.smul {x : B} {f : X} (hf : Extends x f) (c : ℝ) :
    Extends (c • x) (c • f) := by
  intro d
  change c * f _ = ((c : ℂ) * x d).re
  simp [hf d]

def dom (D : Setting R) : Submodule ℝ (BFun D.D) where
  carrier := {x | ∃ f, Extends x f}
  zero_mem' := ⟨0,fun _ => rfl⟩
  add_mem' := by rintro _ _ ⟨_,hf⟩ ⟨_,hg⟩; exact ⟨_,hf.add hg⟩
  smul_mem' := by rintro c _ ⟨_,hf⟩; exact ⟨_,hf.smul c⟩

def read (x : dom D) : X :=
  (show ∃ f, Extends x.1 f from x.2).choose

lemma read_ok (x : dom D) : Extends x.1 (read x) :=
  (show ∃ f, Extends x.1 f from x.2).choose_spec

variable (ν : D.Trace) (h : D.Balanced ν) {A : Set D.Stone} (hA : IsClopen A)

def restriction : dom D →ₗ[ℝ] ℝ where
  toFun x := ν ((1:X).indicator hA * read x)
  map_add' x y := by
    rw [(read_ok (x+y)).unique ((read_ok x).add (read_ok y)),mul_add,map_add]
  map_smul' c x := by
    rw [(read_ok (c • x)).unique ((read_ok x).smul _),mul_smul_comm,map_smul]
    rfl

include h in
lemma upper (x : dom D) :
    restriction ν hA x ≤ ν 1 * ‖x‖ := by
  rw [mul_comm, ← smul_eq_mul, ← map_smul]
  apply sub_nonneg.mp
  change 0 ≤ _ - ν ((1:X).indicator hA * read x)
  rw [← map_sub]
  apply h.nonneg
  intro d
  change 0 ≤ ‖x‖ * 1 - A.indicator (fun _ => 1) d * read x d
  suffices read x d ≤ ‖x‖ by
    by_cases hd : d ∈ A <;> simp [hd]
    exact this
  refine D.plaques.denseRange_diagram.induction_on d (isClosed_le (read x).continuous continuous_const) ?_
  intro t
  rw [read_ok x t]
  exact (Complex.re_le_norm _).trans (norm_apply_le _ _)

include h in
lemma extrapolate : ∃ g : StrongDual ℝ B, ∀ x f, Extends x f →
    g x = ν ((1:X).indicator hA * f) := by
  let L := (restriction ν hA).mkContinuous (ν 1) fun x => by
    rw [Real.norm_eq_abs,abs_le,neg_le]
    refine ⟨?_, upper ν h hA x⟩
    rw [← map_neg]
    simpa using upper ν h hA (-x)
  obtain ⟨g,hg,-⟩ := exists_extension_norm_eq _ L
  refine ⟨g, fun x f e => ?_⟩
  let y : dom D := ⟨x,_,e⟩
  rw [← (read_ok y).unique e]
  exact hg y

open Classical in
public def mean (ν : D.Trace) (h : D.Balanced ν) (A : Set D.Stone) :
    D.plaques.weights →L[ℂ] ℂ :=
  if hA : IsClopen A then
    (StrongDual.extendRCLike (extrapolate ν h hA).choose).comp D.plaques.weights.subtypeL
  else 0

public lemma mean_chip {s} (hs : s ∈ D.plaques.small)
    (hA : IsClopen A) {V : Set D.Stone} (hV : IsClopen V) (e : diag ⁻¹' V = s) :
    mean ν h A (D.plaques.chip hs) =
      ν ((1:X).indicator (hA.inter hV)) := by
  subst s
  rw [mean,dite_eq_left hA]
  let g := (extrapolate ν h hA).choose
  let x := ind (diag ⁻¹' V)
  let f := (1:X).indicator hV
  have e : Extends x f := by
    intro d
    change V.indicator (fun _ => 1) (diag d) = (ind _ d).re
    by_cases t : diag d ∈ V <;> simp [t,ind_apply,Set.indicator]
  have e' : Extends (Complex.I • x) 0 := by
    intro d
    simp [x, ind_apply]
    unfold Set.indicator
    split <;> simp
  have eq : (1:X).indicator hA * f = (1:X).indicator (hA.inter hV) := by
    ext d
    change A.indicator (fun _ => (1:ℝ)) d * V.indicator (fun _ => 1) d =
      (A∩V).indicator (fun _ => 1) d
    by_cases a : d ∈ A <;> by_cases b : d ∈ V <;> simp [Set.indicator,a,b]
  change (g x : ℂ) - Complex.I * (g (Complex.I • x) : ℂ) = _
  unfold g
  rw [(extrapolate ν h hA).choose_spec _ _ e, (extrapolate ν h hA).choose_spec _ _ e',eq]
  simp

open MulOpposite

public lemma mean_invariant (hA : IsClopen A) (j : R.JAll)
    (e : (op j • ·) ⁻¹' A = A) (w : D.plaques.weights) :
    mean ν h A (D.plaques.rep j w) = mean ν h A w := by
  revert w
  refine D.plaques.weight_test _ ?_ ?_ ?_ ?_ ?_
  · exact isClosed_eq ((mean ν h A).continuous.comp (D.plaques.chipAct j).continuous)
      (mean ν h A).continuous
  · simp
  · intro s hs
    obtain ⟨V,hV,rfl⟩ := D.plaques.exists_lift (D.plaques.sub hs)
    rw [D.plaques.rep_chip,
      mean_chip ν h _ hA (hV.preimage (continuous_id.const_smul (op j) :
        Continuous (op j • ·))) (by ext; simp [D.plaques.diagram_smul]),
      mean_chip ν h _ hA hV rfl]
    congr 1
    apply h.invariant _ _ j
    intro d
    have a : op j • d ∈ A ↔ d ∈ A := Set.ext_iff.mp e d
    change (A ∩ _).indicator (fun _ => (1:ℝ)) d =
      (A ∩ V).indicator (fun _ => 1) (op j • d)
    have b : d ∈ A ∩ ((op j • ·) ⁻¹' V) ↔ op j • d ∈ A ∩ V := and_congr a.symm Iff.rfl
    by_cases hv : op j • d ∈ A ∩ V
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (b.mpr hv)]
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem (mt b.mp hv)]
  · intro x y hx hy
    rw [map_add,map_add,map_add,hx,hy]
  · intro c x hx
    rw [map_smul,map_smul,map_smul,hx]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Trace
