module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
import OAI.NumberTheory.Langlands.ResolutionLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedEmb
import OAI.NumberTheory.Langlands.WireSys.Emb.Factor

/-!
# Slant
Horizontal lift through a commuting square of based maps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith WireSys
open scoped Ac

theorem slant
    {R S T U : Arith} {C : Ac.{0}} [Tensor C]
    {F : TFun C R.B} {G : TFun C S.B} {H : TFun C T.B} {I : TFun C U.B}
    {c} [BasedLiftAPI c]
    (m : BasedMap F G) (n : BasedMap G H) (g : BasedMap I H)
    (em : m.CutExact) (en : n.CutExact) (eg : g.CutExact)
    (gen : F.FormGenerates c) (complete : c = true → U.FormComplete)
    (inc : ∀ ⦃X⦄ (p : (F.bundle X).Cut), ∃ q, g.cut q = n.cut (m.cut p)) :
    ∃ i : BasedMap F I, ∀ ⦃X⦄ (p : (F.bundle X).Cut), g.cut (i.cut p) = n.cut (m.cut p) := by
  have le : (m.seq n).emb.range ≤ g.emb.range := by
    rintro _ _ ⟨p,rfl⟩
    obtain ⟨q,e⟩ := inc p
    exact ⟨q,e.trans (m.seq_cut n.toBasedAddMap p).symm⟩
  let u := (m.seq n).emb.liftThrough g.emb le
  have eq {X} (p : (F.bundle X).Cut) : g.cut (u p) = n.cut (m.cut p) :=
    ((m.seq n).emb.app_liftThrough g.emb le p).trans (m.seq_cut n.toBasedAddMap p)
  obtain ⟨i,hi⟩ := BasedLiftAPI.map F I u gen complete (by
    intro X p _
    rw [← g.d_cut eg, eq, n.d_cut en, m.d_cut em])
  exact ⟨i,fun _ p ↦ (congrArg g.cut (hi p)).trans (eq p)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
