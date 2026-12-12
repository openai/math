module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.JetMap
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.FlagsBasic
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic

/-! Flags on holomorphic jets. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Exponential.Siegel Matrix MatrixAnalytic Filter Topology
open scoped Matrix.Norms.Elementwise

section Matrices

variable {ι m n p : Type} [Fintype ι]

def jetMatrix (r : ℕ) (f : (ι → ℂ) → Matrix m n ℂ) : Matrix m n (Jet ι r) :=
  of fun i j => jet r (fun x => f x i j)

variable {f : (ι → ℂ) → Matrix m n ℂ}

theorem jetMatrix_apply (r : ℕ) (i : m) (j : n) :
    jetMatrix r f i j = jet r (fun x => f x i j) := rfl

theorem jetMatrix_const (r : ℕ) (c : Matrix m n ℂ) :
    jetMatrix r (fun _ : ι → ℂ => c) = c.map (algebraMap ℂ _) :=
  Matrix.ext fun _ _ => jet_const ..

theorem jetMatrix_congr (r : ℕ) {g : (ι → ℂ) → Matrix m n ℂ} (h : f =ᶠ[𝓝 0] g) :
    jetMatrix r f = jetMatrix r g :=
  Matrix.ext fun i j => jet_congr r (h.fun_comp (fun a => a i j))

variable [Fintype m] [Fintype n]

theorem jetMatrix_neg (r : ℕ) (hf : AnalyticAt ℂ f 0) :
    jetMatrix r (fun x => -f x) = -jetMatrix r f :=
  Matrix.ext fun i j => jet_neg r (hf.matrix_apply i j)

theorem jetMatrix_sub (r : ℕ) {g : (ι → ℂ) → Matrix m n ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetMatrix r (fun x => f x - g x) = jetMatrix r f - jetMatrix r g :=
  Matrix.ext fun i j => jet_sub r (hf.matrix_apply i j) (hg.matrix_apply i j)

theorem jetMatrix_mul [Fintype p] (r : ℕ) {g : (ι → ℂ) → Matrix n p ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetMatrix r (fun x => f x * g x) = jetMatrix r f * jetMatrix r g := by
  apply Matrix.ext
  intro i j
  simp only [jetMatrix_apply, Matrix.mul_apply]
  rw [jet_sum r (fun k _ => (hf.matrix_apply i k).fun_mul (hg.matrix_apply k j))]
  exact Finset.sum_congr rfl fun k _ => jet_mul r (hf.matrix_apply i k) (hg.matrix_apply k j)

theorem constant_jetMatrix (r : ℕ) (hf : AnalyticAt ℂ f 0) :
    (jetMatrix r f).map Jet.constant = f 0 :=
  Matrix.ext fun i j => constant_jet r (hf.matrix_apply i j)

theorem trunc_jetMatrix {r s : ℕ} (h : s ≤ r) (hf : AnalyticAt ℂ f 0) :
    (jetMatrix r f).map (Jet.trunc h) = jetMatrix s f :=
  Matrix.ext fun i j => jet_trunc h (hf.matrix_apply i j)

end Matrices

namespace Flags

variable {g : ℕ} {a : GLFlag g}

theorem analyticAt_graph (x : Mat g) : AnalyticAt ℂ graph x :=
  analyticAt_const.fromRows analyticAt_id.neg

theorem analyticAt_image (a : GLFlag g) (x : Mat g) : AnalyticAt ℂ (image a) x :=
  analyticAt_const.matrix_mul (analyticAt_graph x)

theorem analyticAt_top (a : GLFlag g) (x : Mat g) : AnalyticAt ℂ (top a) x :=
  (analyticAt_image a x).matrix_submatrix _ _

theorem analyticAt_bottom (a : GLFlag g) (x : Mat g) : AnalyticAt ℂ (bottom a) x :=
  (analyticAt_image a x).matrix_submatrix _ _

theorem analyticAt_act {x : Mat g} (h : Admissible a x) : AnalyticAt ℂ (act a) x :=
  ((analyticAt_bottom a x).matrix_mul ((analyticAt_top a x).matrix_inv h)).neg

theorem Admissible.eventually {x : Mat g} (h : Admissible a x) :
    ∀ᶠ y in 𝓝 x, Admissible a y := by
  simp only [admissible_iff,isUnit_iff_ne_zero] at h ⊢
  exact (analyticAt_top a x).matrix_det.continuousAt.eventually_ne h

variable {ι : Type} [Fintype ι] {f : (ι → ℂ) → Mat g}

theorem jetMatrix_graph (r : ℕ) (hf : AnalyticAt ℂ f 0) :
    jetMatrix r (graph ∘ f) = graph (jetMatrix r f) := by
  apply Matrix.ext
  rintro (i | i) j
  · simp [jetMatrix_apply, graph, one_apply]
  · exact jet_neg r (hf.matrix_apply i j)

theorem jetMatrix_image (r : ℕ) (hf : AnalyticAt ℂ f 0) :
    jetMatrix r (image a ∘ f) = image a (jetMatrix r f) := by
  change jetMatrix r (fun x => _ * (graph ∘ f) x) = _
  rw [jetMatrix_mul r analyticAt_const ((analyticAt_graph _).comp hf),
    jetMatrix_graph _ hf, jetMatrix_const, image]
  simp

theorem admissible_jetMatrix (r : ℕ) (hf : AnalyticAt ℂ f 0) :
    Admissible a (jetMatrix r f) ↔ Admissible a (f 0) := by
  rw [← constant_jetMatrix r hf, admissible_map_iff]

theorem jetMatrix_act (r : ℕ) (hf : AnalyticAt ℂ f 0) (h : Admissible a (f 0)) :
    jetMatrix r (act a ∘ f) = act a (jetMatrix r f) := by
  let g' := act a ∘ f
  have hg : AnalyticAt ℂ g' 0 := (analyticAt_act h).comp hf
  have e : image a (jetMatrix r f) = graph (jetMatrix r g') * jetMatrix r (top a ∘ f) := by
    rw [← jetMatrix_image r hf, ← jetMatrix_graph _ hg,
      ← jetMatrix_mul _ ((analyticAt_graph _).comp hg) ((analyticAt_top a _).comp hf)]
    apply jetMatrix_congr
    filter_upwards [hf.continuousAt.preimage_mem_nhds h.eventually] with x hx
    exact Admissible.image_eq hx
  exact (act_of_image_eq e).2.symm

end Flags
end OAI.NumberTheory.Transcendence.MixedTate.Jets
