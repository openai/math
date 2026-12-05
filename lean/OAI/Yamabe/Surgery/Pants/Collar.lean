module

public import OAI.Yamabe.Surgery.Pants.CollarTopology
public import OAI.Yamabe.Surgery.Pants.Surface
public import OAI.Yamabe.Manifolds.TorusCharts
import OAI.Yamabe.Manifolds.TorusBasic
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace OAI

/-! The cuff and seam charts are local diffeomorphisms by the Fermi coordinate formulas. -/

open Filter Topology
open scoped ContDiff
namespace Yamabe.Surgery.Pants
open Klein Manifolds

local notation "A" => AddCircle (1 : ℝ)
local notation "V" => ℝ × ℝ

private theorem angle_localDiffeomorphismAt (i : Fin 3) (b : Bool) (t : ℝ) :
    LocalDiffeomorphismAt ⊤ (cAngle b i) t := by
  let l : ℝ → ℝ := fun y => if b then 1/2 - (y+mark i) else y+mark i
  have h₁ : ContDiff ℝ ∞ (cAngle b i) := by
    unfold cAngle; cases b <;> simp <;> fun_prop
  have h₂ : ContDiff ℝ ∞ l := by
    cases b <;> simp [l] <;> fun_prop
  refine ⟨l, smooth_iff.mpr h₁ t, smooth_iff.mpr h₂ _, ?_, ?_⟩ <;>
    filter_upwards with s <;> cases b <;> simp [l, cAngle]

variable (i : Fin 3)

private theorem fermi_localDiffeomorphismAt {f g : V → V} (hf : ContDiff ℝ ∞ f)
    (hg : ∀ {x}, x ∈ D → ContDiffAt ℝ ∞ g x)
    (hmem : ∀ x, f x ∈ D) (hl : ∀ x, g (f x) = x)
    (hr : ∀ {x}, x ∈ D → f (g x) = x)
    (z : V) : LocalDiffeomorphismAt ⊤ f z := by
  have hz := isOpen_D.mem_nhds (hmem z)
  refine ⟨g, smooth_iff.mpr hf z,
    SmoothAt.of_contDiffOn (fun _ h => (hg h).contDiffWithinAt) hz,
    Eventually.of_forall hl, ?_⟩
  filter_upwards [hz] with x hx
  exact hr hx

private theorem cuff_localDiffeomorphismAt (p : ℝ) (a : A) (hp : |p| < width) :
    LocalDiffeomorphismAt ⊤ (cuff i) (p,a) := by
  obtain ⟨b,t,ht,rfl⟩ := Pants.exists_cAngle i a
  let f : ℝ → A := fun t => cAngle b i t
  have hf : LocalDiffeomorphismAt ⊤ f t := LocalDiffeomorphismAt.comp (localDiffeomorphismAt_coe_circle _) (angle_localDiffeomorphismAt i b t)
  have hF : LocalDiffeomorphismAt ⊤ (Prod.map id f) (p,t) := LocalDiffeomorphismAt.id.prodMap hf

  have hpanel := localDiffeomorphismAt_panel b (half_subset_W (Pants.fromCuff_half i p t hp ht))
  have hfc := fermi_localDiffeomorphismAt (contDiff_fromCuff i) (contDiffAt_toCuff i)
    (fromCuff_mem_D i) (toCuff_fromCuff i) (fromCuff_toCuff i) (p,t)

  change LocalDiffeomorphismAt ⊤ (cuff i) (Prod.map id f (p,t))
  refine LocalDiffeomorphismAt.of_comp_right ?_ hF
  exact (hpanel.comp hfc).congr (Pants.cuff_panel_local i b (p,t) hp ht)

public theorem cuff_invLocalDiffeomorphismAt {x : ℝ × A} (h : |x.1| < width) :
    LocalInverseAt ⊤ (cuff i) (inverseCollar i) x := by
  have hla : LocalDiffeomorphismAt ⊤ (cuff i) x := cuff_localDiffeomorphismAt i x.1 x.2 h
  apply hla.of_left
  have hc : Continuous fun y : ℝ × A => |y.1| := continuous_fst.abs
  filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with y hy
  exact Pants.inverseCollar_cuff i hy

public theorem cuffL_localDiffeomorphismAt {z : V} (h : |z.1| < width) :
    LocalDiffeomorphismAt ⊤ (cuffL i) z := by
  let F : V → ℝ × A := Prod.map id (fun t => (t : A))
  have hF : LocalDiffeomorphismAt ⊤ F z := LocalDiffeomorphismAt.id.prodMap (localDiffeomorphismAt_coe_circle _)
  have hc : LocalDiffeomorphismAt ⊤ (cuff i) (F z) := cuff_localDiffeomorphismAt i z.1 z.2 h
  exact hc.comp hF

public theorem seamChart_invLocalDiffeomorphismAt {z : V} (hz : z ∈ seamDomain) :
    LocalInverseAt ⊤ (seamChart i) (inverseSeamChart i) z := by
  have he := fermi_localDiffeomorphismAt (contDiff_fromSeam i) (contDiffAt_toSeam i)
    (fromSeam_mem_D i) (toSeam_fromSeam i) (fromSeam_toSeam i) (-z)
  have hn : LocalDiffeomorphismAt ⊤ Neg.neg z := LocalDiffeomorphismAt.cle (ContinuousLinearEquiv.neg ℝ)
  have hpanel := localDiffeomorphismAt_panel false (Pants.fromSeam_mem i hz)
  have h : LocalDiffeomorphismAt ⊤ (seamChart i) z := (hpanel.comp he).comp hn
  apply h.of_left
  filter_upwards [Pants.isOpen_seamDomain.mem_nhds hz] with y hy
  exact Pants.inverseSeamChart_seamChart i hy

end Yamabe.Surgery.Pants

end OAI
