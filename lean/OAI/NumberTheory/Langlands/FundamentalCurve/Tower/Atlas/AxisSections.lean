module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic

/-!
# Sections on one axis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections


namespace Atlas

open WireSys Arith

variable [LevelSourceAPI] [KernelAPI] {B : Base} [B.Valid] [B.R.Ambient]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K] {J : Type} [Finite J]
    (A : T.Atlas) [A.Valid] {w : ℝ} (hw : 0 ≤ w) {X : B.R.N}

theorem mem_sections (p : T.unary.pred X) :
    T.D.sub.mem (X := X ⊗ₒ A.wire hw)
      (A.label.source.sections T.sample w (B.R.ofN X) p.val) := by
  let L : T.Level := .full
  have hp : T.sample.Core (B.R.ofN X) p.val :=
    (L.mem_iff_core (Y := X) _).mp p.property
  have h := A.isTape.source_good.sectionLaws.clear_sections hw hp
  exact (L.mem_iff_core (Y := X ⊗ₒ A.wire hw) _).mpr
    (L.sample_action.core_clear (B.R.neutral_ofN _) h)

variable [T.ProductLaws]

omit [KernelAPI] in
private theorem gap_test_axis (y : J) (p : T.unary.pred X)
    (q : T.unary.pred (X ⊗ₒ A.wire hw)) (f : Profile T.K) (z : T.Z) :
    gap (T.axis y q) (A.test y hw (T.axis y p) f z) =
      gap q.val (A.label.source.test T.sample w (B.R.ofN X) p.val f z) := by
  let L : T.Level := .full
  have hk : T.D.sub.mem (X := A.wire hw) (A.label.kernel w (f.right z)) :=
    A.isTape.mem_kernel hw _
  erw [test, kernel, T.actAt_axis, T.enter_of_mem y hk, ← Emb.app_cyl, ← Emb.app_lcyl,
    ← RawPP.Hom.app_sup, Emb.gap_app, ← T.D.sub.incl.gap_app, RawPP.Hom.app_sup,
    Emb.app_cyl, Emb.app_lcyl, wires_cyl, wires_lcyl, ← T.D.eval_incl]
  have he := L.eval_eq_act (Y := X) z p.val
  change T.D.eval z (T.D.sub.incl p) = _ at he
  rw [he]
  rfl

theorem isSection_axis (y : J) (p : T.unary.pred X)
    (q : T.unary.pred (X ⊗ₒ A.wire hw)) :
    A.IsSection y hw (T.axis y p) (T.axis y q) ↔
      q.val ≤ A.label.source.sections T.sample w (B.R.ofN X) p.val := by
  let L : T.Level := .full
  have hp : T.sample.Core (B.R.ofN X) p.val :=
    (L.mem_iff_core (Y := X) _).mp p.property
  have ha : A.label.source.Good T.sample 1 := A.isTape.source_good
  rw [ha.sectionLaws.le_sections hw hp]
  simp only [IsSection, A.gap_test_axis]
  rfl

theorem sections_axis (y : J) (p : T.unary.pred X) :
    A.sections y hw (T.axis y p) =
      T.enter y (A.label.source.sections T.sample w (B.R.ofN X) p.val) := by
  let f : _root_.Unit ↪ J := ⟨fun _ => y, fun _ _ _ => Subsingleton.elim ..⟩
  let q : T.unary.pred (X ⊗ₒ A.wire hw) := ⟨_, A.mem_sections hw p⟩
  have h1 : A.sections () hw (T.axis () p) = T.axis () q := by
    refine le_antisymm ?_ ((A.sections_greatest _ _ _).2
      ((A.isSection_axis ..).mpr le_rfl))
    obtain ⟨r,hr⟩ := T.axis_surjective () (A.sections () hw (T.axis () p))
    rw [← hr]
    apply (T.axis ()).app_le_app.mpr
    exact (A.isSection_axis hw () p r).mp (hr.symm ▸ A.isSection_sections _ _ _)
  rw [T.enter_of_mem y (A.mem_sections hw p)]
  change A.sections (f ()) hw (T.axis (f ()) p) = T.axis (f ()) q
  rw [← T.reindex_axis, A.sections_reindex, h1, T.reindex_axis]

end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
