module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.CrossAxis
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.AxisSections
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Diagonal pair of full-level tapes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas

open scoped Ac
open ArithmeticIntersections WireSys Arith

variable [LevelSourceAPI] [KernelAPI] {B : Base} [B.Valid] [B.R.Ambient]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    (A : T.Atlas) [A.Valid] {w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v)

/-- Diagonal of a profile in two atlas tapes. A predicate here
to facilitate moving into products; the underlying cut is clear. -/
def unaryDiagonal (f : Profile T.K) : T.unary.pred (A.wire hw ⊗ₒ A.wire hv) :=
  ⟨A.label.source.diagonal A.label.source T.sample w v f,
    A.mem_sections hv (A.unaryKernel hw f)⟩

theorem unaryDiagonal_clear (f : Profile T.K) :
    ((A.tape.T w).tensor (A.tape.T v)).Clear (A.unaryDiagonal hw hv f).val := by
  have h := A.isTape.source_good.sectionLaws
  exact h.clear_sections hv (h.core_ker hw f)

/-- Rake inequality for any rectangle. -/
theorem unaryDiagonal_le {f a b : Profile T.K} (h : f.Rect a b) :
    (A.unaryDiagonal hw hv f).val ≤
      (A.label.kernel w a).tensor ⊤ ⊔ Sb.tensor ⊤ (A.label.kernel v b) := by
  rw [Sb.tensor_top, Sb.top_tensor]
  exact (A.isTape.source_good.pair A.isTape.source_good).diagonal_le hw hv h

theorem unaryDiagonal_dual {f : Profile T.K} (hf : LowerSemicontinuous f) :
    T.unary.map (tBraid _ _).hom (A.unaryDiagonal hw hv f) =
      A.unaryDiagonal hv hw f.dual := by
  let W := A.tape.T w
  let V := A.tape.T v
  apply T.D.sub.incl.injective
  rw [RawPP.Hom.app_map]
  change ((W.tensor V).map (V.tensor W) (tBraid W.obj V.obj).hom).push
      (A.label.source.diagonal A.label.source T.sample w v f) =
    A.label.source.diagonal A.label.source T.sample v w f.dual
  rw [Bundle.map_tBraid_hom]
  have h : A.label.source.PairLaws A.label.source T.sample :=
    A.isTape.source_good.pair A.isTape.source_good
  rw [h.diagonal_dual hw hv hf]
  exact (tBraid W.gen V.gen).hom_epic.push_pull _

variable [T.ProductLaws] {J : Type} [Finite J]

/-- On any one axis, sections of a kernel
are given by a diagonal, entered via any axis. -/
theorem sections_kernel (y x : J) (f : Profile T.K) :
    A.sections y hv (A.kernel y hw f) = T.axis x (A.unaryDiagonal hw hv f) := by
  rw [kernel_axis, sections_axis, ← T.enter_incl]
  exact T.enter_clear (A.unaryDiagonal_clear hw hv f) y x

theorem braid_sections_kernel (y x : J) {f : Profile T.K} (hf : LowerSemicontinuous f) :
    (T.prod J).map (tBraid _ _).hom (A.sections y hv (A.kernel y hw f)) =
      T.axis x (A.unaryDiagonal hv hw f.dual) := by
  rw [A.sections_kernel hw hv y x, ← RawPP.Hom.app_map, A.unaryDiagonal_dual hw hv hf]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas
