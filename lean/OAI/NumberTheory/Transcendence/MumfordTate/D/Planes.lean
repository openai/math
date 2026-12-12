module

public import OAI.NumberTheory.Transcendence.Shared.ExpScale
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection

/-!
# Parallel-plane matrix estimates

For paper 1 §D. We use a graph projection onto a hyperplane, along a basis vector.
Given varying hyperplane, we can perturb each projection by super-exponentially
small amounts so that it fixes all super-exponentially-small-value directions
and still kills the same basis vector.
-/

@[expose] public section
noncomputable section

open Matrix Filter

namespace OAI.NumberTheory.Transcendence.MumfordTate.D

section Geometry
variable {B : Type} [DecidableEq B] {K : Type*} [Field K]

/-- Project along coordinate `p` onto the kernel of `f`, assuming `f p ≠ 0`. -/
def graph (p : B) (f : B → K) : Matrix B B K :=
  1 - Matrix.vecMulVec (Pi.single p ((f p)⁻¹)) f

lemma graph_apply (p : B) (f : B → K) (i j) :
    graph p f i j = (if i = j then 1 else 0) -
      (if i = p then (f p)⁻¹ else 0) * f j := by
  simp [graph, Matrix.one_apply, vecMulVec_apply, Pi.single_apply]

lemma graph_map {K' : Type*} [Field K'] {F : Type*} [FunLike F K K'] [RingHomClass F K K']
    (g : F) (p : B) (f : B → K) : (graph p f).map g = graph p (g ∘ f) := by
  ext i j
  simp [graph_apply, apply_ite g]

variable [Fintype B]

lemma graph_mulVec (p : B) (f v : B → K) :
    graph p f *ᵥ v = v - Pi.single p ((f p)⁻¹ * (f ⬝ᵥ v)) := by
  rw [graph, sub_mulVec, one_mulVec, vecMulVec_mulVec]
  congr 1
  ext i
  simp [Pi.single_apply]

lemma graph_free {p : B} (f v : B → K) {b : B} (hb : b ≠ p) :
    (graph p f *ᵥ v) b = v b := by
  simp [graph_mulVec, hb]

lemma graph_single {p : B} {f : B → K} (hf : f p ≠ 0) :
    graph p f *ᵥ Pi.single p 1 = 0 := by
  rw [graph_mulVec]
  simp [hf]

lemma graph_dot {p : B} {f : B → K} (hf : f p ≠ 0) (v) :
    f ⬝ᵥ (graph p f *ᵥ v) = 0 := by
  rw [graph_mulVec]
  simp [hf]

/-- Calibration: solve for x from x off p and f⬝x at p. -/
def solution (p : B) (f : B → K) : Matrix B B K :=
  graph p f + Matrix.single p p ((f p)⁻¹)

lemma solution_mulVec (p : B) (f v : B → K) :
    solution p f *ᵥ v = graph p f *ᵥ v + Pi.single p ((f p)⁻¹ * v p) := by
  rw [solution, add_mulVec, single_mulVec]
  rfl

lemma calibration {p : B} {f : B → K} (hf : f p ≠ 0) :
    Matrix.updateRow 1 p f * solution p f = 1 := by
  apply ext_of_mulVec_single
  intro b
  generalize (Pi.single b 1 : B → K) = v
  rw [← mulVec_mulVec, updateRow_mulVec, one_mulVec, one_mulVec,
    solution_mulVec]
  ext i
  by_cases h : i = p
  · simp [h, graph_dot hf, hf]
  · simp [h, graph_free _ _ h]

end Geometry

variable {ι : Type*} (s : ExpScale ι) {B : Type} [Fintype B]

/-- Super-exponentially small-value directions. -/
def flat (f : ι → B → ℂ) : Submodule ℂ (B → ℂ) where
  carrier := {v | s.Tiny fun i => f i ⬝ᵥ v}
  zero_mem' := by
    change s.Tiny _
    simp only [dotProduct_zero]
    exact s.tiny_zero
  add_mem' {v w} hv hw := by
    change s.Tiny _
    simp only [dotProduct_add]
    exact ExpScale.Tiny.add hv hw
  smul_mem' c v hv := by
    change s.Tiny _
    simp only [dotProduct_smul]
    exact (s.mild_const c).smul_tiny hv

lemma mem_flat {f : ι → B → ℂ} {v} :
    v ∈ flat s f ↔ s.Tiny fun i => f i ⬝ᵥ v := Iff.rfl

lemma exists_pivot {f : ι → B → ℂ} (h : flat s f ≠ ⊤) :
    ∃ p : B, ¬ s.Tiny fun i => f i p := by
  by_contra! hn
  apply h
  refine top_unique fun v _ => (mem_flat s).mpr ?_
  exact ExpScale.tiny_sum fun p _ => (hn p).mul_mild (s.mild_const _)

variable [DecidableEq B]

lemma mild_graph {f : ι → B → ℂ} (hf : s.Mild f) {p} (hp : ¬ s.Tiny fun i => f i p)
    (a b) : s.Mild fun i => graph p (f i) a b := by
  simp only [graph_apply]
  refine (s.mild_const _).sub (ExpScale.Mild.mul ?_ (hf.apply b))
  by_cases h : a = p
  · simpa only [ite_eq_left h] using s.mild_inv hp
  · simp only [ite_eq_right h]; exact s.mild_const _

/-- Perturb `graph` to fix the whole flat. -/
lemma perturb {f : ι → B → ℂ} {p} (hp : ¬ s.Tiny fun i => f i p) :
    ∃ L : ι → Matrix B B ℂ,
      (∀ i, ∀ v ∈ flat s f, L i *ᵥ v = v) ∧
      (∀ᶠ i in s.U, L i *ᵥ Pi.single p 1 = 0) ∧
      (∀ a b, s.Tiny fun i => graph p (f i) a b - L i a b) := by
  have h : Pi.single p 1 ∉ flat s f := by simpa [mem_flat]
  obtain ⟨Q, hQ, hc⟩ := (Submodule.disjoint_span_singleton_of_notMem h).symm.exists_isCompl
  let R := Matrix.toLin'.symm ((flat s f).projection Q hc.symm)
  have r v : R *ᵥ v = (flat s f).projection Q hc.symm v := by
    rw [← Matrix.toLin'_apply, LinearEquiv.apply_symm_apply]
  refine ⟨fun i => graph p (f i) - (graph p (f i) * R - R), ?_, ?_, ?_⟩
  · intro i v hv
    rw [sub_mulVec, sub_mulVec, ← mulVec_mulVec, r,
      Submodule.projection_apply_of_mem_left _ hv, sub_sub_cancel]
  · have he : Pi.single p 1 ∈ Q := hQ (Submodule.mem_span_singleton_self _)
    filter_upwards [s.ne_zero_of_not_tiny hp] with i hi
    rw [sub_mulVec, sub_mulVec, ← mulVec_mulVec, r,
      Submodule.projection_apply_of_mem_right _ he, mulVec_zero, graph_single hi]
    simp
  · intro a b
    simp only [Matrix.sub_apply, sub_sub_cancel]
    change s.Tiny fun i => (graph p (f i) *ᵥ R.col b) a - R.col b a
    simp only [graph_mulVec, Pi.sub_apply, sub_sub_cancel_left, Pi.single_apply]
    apply ExpScale.Tiny.neg
    by_cases ha : a = p
    · simp only [ite_eq_left ha]
      apply (s.mild_inv hp).mul_tiny
      rw [← mem_flat, ← mulVec_single_one, r]
      exact Submodule.projection_apply_mem ..
    · simp only [ite_eq_right ha]
      exact s.tiny_zero

end OAI.NumberTheory.Transcendence.MumfordTate.D
