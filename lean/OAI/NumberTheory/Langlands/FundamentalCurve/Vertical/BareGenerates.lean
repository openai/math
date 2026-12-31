module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm

/-! # Form generation in untwisted scenes -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
open ArithmeticIntersections Arith
open scoped Ac

private theorem triv {C : Ac.{0}} {R : Arith} (F : AF C R.B)
    {ι : Type} {l : ι → R.UnitForm} (h : ∀ i, l i = 0)
    {X} (e : LineExpr ι X) :
    e.eval F l = (F.bundle X).form := by
  induction e with
  | wire => rw [LineExpr.eval]
  | shift i _ ih => rw [LineExpr.eval, h, zero_vadd, ih]
  | @bip X Y _ _ a b =>
    have p : (F.seq R.gen).bipIso X Y = R.gen.iso (F.bipIso X Y) := by
      apply IsoA.ext; apply bip.ext_in
      · rw [AF.bipIso_hom_fst]
        exact (congrArg R.gen.map (F.bipIso_hom_fst X Y)).symm.trans
          ((R.gen.map_seq ..).trans (congrArg _ (R.gen_map_fst ..)))
      · rw [AF.bipIso_hom_snd]
        exact (congrArg R.gen.map (F.bipIso_hom_snd X Y)).symm.trans
          ((R.gen.map_seq ..).trans (congrArg _ (R.gen_map_snd ..)))
    rw [LineExpr.eval, a, b, AF.bipForm, Bundle.bip_form, p]
    exact R.reframe_gen_iso (F.bipIso X Y).symm

public theorem Scene.Good.formGenerates
    {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    {L : T.Level} {S : Scene y L .bare} (h : S.Good) :
    S.F.FormGenerates false where
  generic := h.generates.generic
  forms _ f := by
    have z i : S.line i = 0 := by
      have : i = 0 := Label.ext (i.bare rfl)
      rw [this, h.lines.zero]
    obtain ⟨X,e,a⟩ := h.generates.forms f
    rw [triv _ z] at a
    exact ⟨X,a⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
