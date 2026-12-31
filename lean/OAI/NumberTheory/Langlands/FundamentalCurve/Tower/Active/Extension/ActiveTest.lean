module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.ActiveFront
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.WireSys.ArithModel.ModelPair
import OAI.Combinatorics.Langlands.AsymTest.Approx.AsymRange

/-!
# Sections in horizontal extensions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

namespace Active

variable (e : T.Active y) (A : T.Atlas) [A.Valid] {w : ℝ}

namespace Extension

variable {e} {S : WireSys B.R.N} (E : e.Extension S) [E.Invariant]
  [e.Front A]

omit [E.Invariant] in
theorem kernel_cut (hw : 0 ≤ w) (f : Profile T.K) :
    E.model.cut (E.extend (A.kernel y hw f)) = (e.atlas A).label.source.ker w f :=
  (E.extends_cut _).trans (Front.kernel hw f)

theorem exists_test (hw : 0 ≤ w) (p : S.pred X) (f : Profile T.K) (z : T.Z) :
    ∃ q, E.model.pair X (A.wire hw) q =
      (e.atlas A).label.source.test e.tower.sample w (e.F.bundle X) (E.model.cut p) f z := by
  obtain ⟨r,hr⟩ := Invariant.act (E := E) p z
  exact ⟨_,(E.model.pair_boxPlus r _).trans
    (congrArg₂ Sb.boxPlus hr (E.kernel_cut A hw (f.right z)))⟩

variable [SecondCountableTopology T.K] [KernelAPI] [e.R.Ambient] [S.Complete]

theorem exists_section (hw : 0 ≤ w) (p : S.pred X) :
    ∃ q, E.model.pair X (A.wire hw) q =
      (e.atlas A).label.source.sections e.tower.sample w (e.F.bundle X) (E.model.cut p) :=
  ((e.front_good A).sectionLaws.approx hw (E.core p)).mem_range
    (E.model.pair X (A.wire hw)) (E.model.pair_scale ..) (E.exists_test A hw p)

end Extension
end Active
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
