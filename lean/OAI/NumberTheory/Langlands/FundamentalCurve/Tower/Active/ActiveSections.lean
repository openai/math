module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Extension.ActiveTest

/-!
# Sections in the product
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

variable [e.Front A] [e.Here]

theorem pair_test (hw : 0 ≤ w) (p : (T.prod J).pred X) (f : Profile T.K) (z : T.Z) :
    e.model.pair X (A.wire hw) (A.test y hw p f z) =
      (e.atlas A).label.source.test e.tower.sample w (e.F.bundle X) (e.cut p) f z :=
  (e.model.pair_boxPlus _ _).trans (congrArg₂ Sb.boxPlus (Here.act z p) (Front.kernel hw _))

variable [SecondCountableTopology T.K] [KernelAPI] [e.R.Ambient]

theorem isSection_iff (hw : 0 ≤ w) (p : (T.prod J).pred X)
    (q : (T.prod J).pred (X ⊗ₒ A.wire hw)) :
    A.IsSection y hw p q ↔ e.model.pair X (A.wire hw) q ≤
      (e.atlas A).label.source.sections e.tower.sample w (e.F.bundle X) (e.cut p) := by
  rw [(e.front_good A).sectionLaws.le_sections hw (Here.core p)]
  simp only [KernelSource.IsSection, ← e.pair_test A hw p,
    RankHom.gap_apply, ArithModel.pair_scale, one_mul]
  rfl

variable [T.product.Valid]

theorem pair_sections (hw : 0 ≤ w) (p : (T.prod J).pred X) :
    e.model.pair X (A.wire hw) (A.sections y hw p) =
      (e.atlas A).label.source.sections e.tower.sample w (e.F.bundle X) (e.cut p) := by
  obtain ⟨q,hq⟩ := e.self.exists_section A hw p
  change e.model.pair X (A.wire hw) q = (e.atlas A).label.source.sections _ w _ (e.cut p) at hq
  have iff (r) : A.IsSection y hw p r ↔ r ≤ q := by
    rw [e.isSection_iff, ← hq]
    exact RankHom.le_iff_le _ (by simp) _ _
  have g : IsGreatest {r | A.IsSection y hw p r} q :=
    ⟨(iff _).mpr le_rfl,fun _ => (iff _).mp⟩
  have h : ∃ q, IsGreatest {r | A.IsSection y hw p r} q := ⟨_,g⟩
  rw [Atlas.sections,Tape.Label.greatest,dite_eq_left h,h.choose_spec.unique g]
  exact hq

include e in
theorem sections_greatest (hw : 0 ≤ w) (p : (T.prod J).pred X) :
    IsGreatest { q | A.IsSection y hw p q } (A.sections y hw p) := by
  have iff (r) : A.IsSection y hw p r ↔ r ≤ A.sections y hw p := by
    rw [e.isSection_iff, ← e.pair_sections]
    exact RankHom.le_iff_le _ (by simp) _ _
  exact ⟨(iff _).mpr le_rfl,fun _ => (iff _).mp⟩

end Active
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
