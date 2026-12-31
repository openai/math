module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws

/-!
# Kernel operations in a product

Transport from full-level source laws to unary then any axis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas

open scoped Ac
open ArithmeticIntersections WireSys TimeGroup Filter

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] {J : Type} [Finite J]
    [LevelSourceAPI] (A : T.Atlas) [A.Valid] (y : J) {w : ℝ} (hw : 0 ≤ w)

/-- Kernel in the unary system. -/
def unaryKernel (f : Profile T.K) : T.unary.pred (A.wire hw) :=
  ⟨A.label.kernel w f, A.isTape.mem_kernel hw f⟩

theorem kernel_axis (f : Profile T.K) :
    A.kernel y hw f = T.axis y (A.unaryKernel hw f) :=
  T.enter_incl y (A.unaryKernel hw f)

theorem rk_kernel (f : Profile T.K) :
    rk (A.kernel y hw f) = A.tape.mult * max (w - f.mass) 0 := by
  rw [kernel_axis, Emb.rk_app]
  exact A.isTape.source_good.rk_ker hw f

theorem rk_kernel_of_le {f : Profile T.K} (h : f.mass ≤ w) :
    rk (A.kernel y hw f) = A.tape.mult * (w - f.mass) := by
  rw [rk_kernel, max_eq_left (sub_nonneg.mpr h)]

theorem gap_kernel_le (f g : Profile T.K) :
    gap (A.kernel y hw f) (A.kernel y hw g) ≤ A.tape.mult * (g - f).mass := by
  rw [kernel_axis, kernel_axis, Emb.gap_app]
  exact A.isTape.source_good.gap_ker_le hw f g

theorem kernel_le_of_ae {f g : Profile T.K} (h : f.toFun ≤ᵐ[kappa T.K] g.toFun) :
    A.kernel y hw g ≤ A.kernel y hw f := by
  rw [kernel_axis, kernel_axis, Emb.app_le_app]
  exact A.isTape.source_good.ker_le_of_ae hw h

theorem kernel_congr_ae {f g : Profile T.K} (h : f.toFun =ᵐ[kappa T.K] g.toFun) :
    A.kernel y hw f = A.kernel y hw g :=
  (A.kernel_le_of_ae y hw h.symm.le).antisymm (A.kernel_le_of_ae y hw h.le)

theorem kernel_antitone : Antitone (A.kernel y hw) :=
  fun _ _ h => A.kernel_le_of_ae y hw (.of_forall h)

theorem kernel_sup (f g : Profile T.K) :
    A.kernel y hw (f ⊔ g) = A.kernel y hw f ⊓ A.kernel y hw g := by
  rw [kernel_axis, kernel_axis, kernel_axis, ← RawPP.Hom.app_inf]
  exact congrArg _ (T.D.sub.incl.injective (A.isTape.source_good.ker_sup hw f g))

theorem kernel_inf {f g : Profile T.K} (h : (f ⊔ g).mass ≤ w) :
    A.kernel y hw (f ⊓ g) = A.kernel y hw f ⊔ A.kernel y hw g := by
  rw [kernel_axis, kernel_axis, kernel_axis, ← RawPP.Hom.app_sup]
  exact congrArg _ (T.D.sub.incl.injective (A.isTape.source_good.ker_inf h))

theorem kernel_zero : A.kernel y hw 0 = ⊤ := by
  rw [kernel_axis, ← (T.axis y).app_top]
  exact congrArg _ (T.D.sub.incl.injective (A.isTape.source_good.ker_zero hw))

theorem reindex_kernel {I : Type} [Finite I] (e : J ↪ I) (f : Profile T.K) :
    T.reindex e (A.kernel y hw f) = A.kernel (e y) hw f := by
  rw [kernel_axis, kernel_axis, T.reindex_axis]

theorem dist_kernel_le (f g : Profile T.K) :
    dist (A.kernel y hw f) (A.kernel y hw g) ≤ A.tape.mult * dist f g := by
  rw [kernel_axis, kernel_axis, Emb.dist_app]
  exact A.isTape.source_good.dist_ker_le hw f g

theorem continuous_kernel : Continuous (A.kernel y hw) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨A.tape.mult, A.tapeValid.mult_pos.le⟩)
    (A.dist_kernel_le y hw)).continuous

variable [T.ProductLaws]

theorem d_kernel (f : Profile T.K) :
    T.d y (A.kernel y hw f) = (A.tape.T w).d (A.label.kernel w f) := by
  rw [kernel_axis, T.d_axis]
  rfl

theorem act_kernel (z : J → T.Z) (f : Profile T.K) :
    T.act z (A.kernel y hw f) = A.kernel y hw (f.right (z y)) := by
  rw [kernel_axis, kernel_axis, T.act_axis]
  apply congrArg
  apply T.D.sub.incl.injective
  rw [← T.D.eval_incl]
  exact A.isTape.eval_kernel hw f _

theorem actAt_kernel (z : T.Z) (f : Profile T.K) :
    T.actAt y z (A.kernel y hw f) = A.kernel y hw (f.right z) := by
  rw [T.actAt_eq, act_kernel, T.here_self]

variable {y hw}

theorem kernel_const {i : J} (hi : i ≠ y) (hw : 0 ≤ w) (f : Profile T.K) :
    (T.const y).mem (A.kernel i hw f) := by
  rw [kernel_axis]
  exact T.axis_const hi.symm _

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas
