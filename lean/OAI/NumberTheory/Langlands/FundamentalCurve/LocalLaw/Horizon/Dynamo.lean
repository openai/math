module

public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Framed derivatives

Simple smooth germ calculus and derivatives in a moving frame.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
variable {f g : E → F} {x : E}

/-- Smooth on a neighborhood. -/
def Silk (f : E → F) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

lemma silk_of (h : ContDiff ℝ ∞ f) : Silk f x :=
  .of_forall fun _ => h.contDiffAt

lemma silk_const {c : F} : Silk (fun _ => c) x :=
  silk_of contDiff_const

namespace Silk

lemma near (h : Silk f x) : ∀ᶠ y in 𝓝 x, Silk f y :=
  eventually_eventually_nhds.mpr h

lemma cd (h : Silk f x) : ContDiffAt ℝ ∞ f x := mem_of_mem_nhds h

lemma diff (h : Silk f x) : DifferentiableAt ℝ f x :=
  h.cd.differentiableAt (by simp)

lemma has (h : Silk f x) : HasFDerivAt f (fderiv ℝ f x) x :=
  h.diff.hasFDerivAt

lemma cont (h : Silk f x) : ContinuousAt f x := h.cd.continuousAt

lemma congr (h : Silk f x) (k : f =ᶠ[𝓝 x] g) : Silk g x := by
  filter_upwards [h, eventually_eventually_nhds.mpr k.symm] with y hy e
  exact hy.congr_of_eventuallyEq e

lemma slope (h : Silk f x) : Silk (fderiv ℝ f) x := by
  filter_upwards [h] with y hy using hy.fderiv_right (by simp)

lemma sym (h : Silk f x) : IsSymmSndFDerivAt ℝ f x :=
  h.cd.isSymmSndFDerivAt (by simp)

lemma comp {g : F → G} (k : Silk g (f x)) (h : Silk f x) :
    Silk (fun x => g (f x)) x := by
  filter_upwards [h, h.cont.eventually k] with y a b using b.comp y a

lemma lin (h : Silk f x) (L : F →L[ℝ] G) : Silk (fun y => L (f y)) x :=
  (silk_of L.contDiff).comp h

lemma add (h : Silk f x) (k : Silk g x) : Silk (fun y => f y + g y) x := by
  filter_upwards [h,k] with y a b using a.add b

lemma sub (h : Silk f x) (k : Silk g x) : Silk (fun y => f y - g y) x := by
  filter_upwards [h,k] with y a b using a.sub b

lemma mul {f g : E → A} (h : Silk f x) (k : Silk g x) :
    Silk (fun y => f y * g y) x := by
  filter_upwards [h,k] with y a b using a.mul b

lemma smul {s : E → ℝ} (h : Silk s x) (k : Silk f x) :
    Silk (fun y => s y • f y) x := by
  filter_upwards [h,k] with y a b using a.smul b

lemma act {L : E → F →L[ℝ] G} (h : Silk L x) (k : Silk f x) :
    Silk (fun y => L y (f y)) x := by
  filter_upwards [h,k] with y a b using a.clm_apply b

lemma inv {s : E → ℝ} (h : Silk s x) (n : s x ≠ 0) :
    Silk (fun y => (s y)⁻¹) x := by
  filter_upwards [h,h.cont.eventually_ne n] with y a b using a.inv b

end Silk

lemma silk_sum {ι : Type} [Fintype ι] {f : ι → E → F}
    (h : ∀ i, Silk (f i) x) : Silk (fun y => ∑ i, f i y) x := by
  filter_upwards [eventually_all.mpr h] with y k
  exact ContDiffAt.sum (fun i _ => k i)

lemma silk_pi {ι : Type} [Fintype ι] {f : E → ι → F}
    (h : ∀ i, Silk (fun y => f y i) x) : Silk f x := by
  filter_upwards [eventually_all.mpr h] with y k
  exact contDiffAt_pi.mpr k

abbrev Belt (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E → E →L[ℝ] E

variable (B : Belt E)

/-- Gradient in moving frame. -/
def crank (f : E → F) (x : E) : E →L[ℝ] F :=
  (fderiv ℝ f x).comp (B x)

lemma crank_apply (f : E → F) (x v : E) : crank B f x v = fderiv ℝ f x (B x v) := rfl

lemma crank_congr (k : f =ᶠ[𝓝 x] g) : crank B f x = crank B g x := by
  rw [crank,crank,k.fderiv_eq]

lemma crank_congr₂ (k : f =ᶠ[𝓝 x] g) :
    crank B (crank B f) x = crank B (crank B g) x :=
  crank_congr B (by
    filter_upwards [eventually_eventually_nhds.mpr k] with y e
    exact crank_congr B e)

@[simp] lemma crank_const (c : F) :
    crank B (fun _ => c) = fun _ => 0 := by
  funext x
  rw [crank,fderiv_fun_const]
  rfl

lemma crank_add (h : Silk f x) (k : Silk g x) :
    crank B (fun y => f y + g y) x = crank B f x + crank B g x := by
  rw [crank,fderiv_fun_add h.diff k.diff]
  rfl

lemma crank_sub (h : Silk f x) (k : Silk g x) :
    crank B (fun y => f y - g y) x = crank B f x - crank B g x := by
  rw [crank,fderiv_fun_sub h.diff k.diff]
  rfl

lemma crank_lin (h : Silk f x) (L : F →L[ℝ] G) (v) :
    crank B (fun y => L (f y)) x v = L (crank B f x v) := by
  exact DFunLike.congr_fun (L.hasFDerivAt.comp x h.has).fderiv (B x v)

lemma crank_mul {f g : E → A} (h : Silk f x) (k : Silk g x) (v) :
    crank B (fun y => f y * g y) x v =
      crank B f x v * g x + f x * crank B g x v := by
  rw [add_comm]
  exact DFunLike.congr_fun (h.has.mul' k.has).fderiv (B x v)

lemma crank_smul {s : E → ℝ} (h : Silk s x) (k : Silk f x) (v) :
    crank B (fun y => s y • f y) x v =
      crank B s x v • f x + s x • crank B f x v := by
  rw [add_comm]
  exact DFunLike.congr_fun (h.has.smul k.has).fderiv (B x v)

lemma crank_act {L : E → F →L[ℝ] G} (h : Silk L x) (k : Silk f x) (v) :
    crank B (fun y => L y (f y)) x v =
      crank B L x v (f x) + L x (crank B f x v) := by
  rw [crank,fderiv_clm_apply h.diff k.diff,add_comm]
  rfl

lemma crank_eval {L : E → F →L[ℝ] G} (h : Silk L x) (v w) :
    crank B (fun y => L y w) x v = crank B L x v w :=
  crank_lin B h (ContinuousLinearMap.apply ℝ G w) _

variable {B}

lemma Silk.crank (h : Silk f x) (s : Silk B x) : Silk (crank B f) x := by
  filter_upwards [h.slope,s] with y a b using a.clm_comp b

lemma crank_two (s : Silk B x) (h : Silk f x) (u v) :
    crank B (crank B f) x u v =
      fderiv ℝ (fderiv ℝ f) x (B x u) (B x v) +
      fderiv ℝ f x (crank B B x u v) := by
  rw [← crank_eval B (h.crank s)]
  simp only [crank_apply (f:=f)]
  rw [crank_act B h.slope (s.act silk_const), crank_eval B s]
  rfl

lemma crank_swap (s : Silk B x) (h : Silk f x) (u v) :
    crank B (crank B f) x u v - crank B (crank B f) x v u =
      fderiv ℝ f x (crank B B x u v - crank B B x v u) := by
  rw [crank_two s h,crank_two s h,h.sym (B x u),map_sub]
  abel

lemma crank_add₂ (s : Silk B x) (h : Silk f x) (k : Silk g x) :
    crank B (crank B (fun y => f y + g y)) x =
      crank B (crank B f) x + crank B (crank B g) x := by
  rw [← crank_add B (h.crank s) (k.crank s)]
  apply crank_congr
  filter_upwards [h.near,k.near] with y a b using crank_add B a b

lemma crank_lin₂ (s : Silk B x) (h : Silk f x) (L : F →L[ℝ] G) (u v) :
    crank B (crank B (fun y => L (f y))) x u v =
      L (crank B (crank B f) x u v) := by
  rw [← crank_eval B ((h.lin L).crank s), ← crank_eval B (h.crank s),
    ← crank_lin B ((h.crank s).act silk_const)]
  refine DFunLike.congr_fun (crank_congr B ?_) u
  filter_upwards [h.near] with y a using crank_lin B a L v

lemma crank_mul₂ (s : Silk B x) {f g : E → A} (h : Silk f x) (k : Silk g x) (u v) :
    crank B (crank B (fun y => f y * g y)) x u v =
      crank B (crank B f) x u v * g x + crank B f x v * crank B g x u +
      (crank B f x u * crank B g x v + f x * crank B (crank B g) x u v) := by
  rw [← crank_eval B ((h.mul k).crank s)]
  trans crank B (fun y => crank B f y v * g y + f y * crank B g y v) x u
  · refine DFunLike.congr_fun (crank_congr B ?_) _
    filter_upwards [h.near,k.near] with y a b using crank_mul B a b v
  have h₁ := (h.crank s).act (silk_const (c:=v))
  have k₁ := (k.crank s).act (silk_const (c:=v))
  rw [crank_add B (h₁.mul k) (h.mul k₁), add_apply,
    crank_mul B h₁ k,crank_mul B h k₁, crank_eval B (h.crank s),crank_eval B (k.crank s)]

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
