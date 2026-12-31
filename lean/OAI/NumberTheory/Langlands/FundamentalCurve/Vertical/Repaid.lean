module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.IntervalBundle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongAt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineSend
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree

/-!
# Optimizer test on based wire forms
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith} {C : Ac} [Tensor C]

def Repaid (A : R.Bundle) (s : Set A.Cut) :=
  ∀ (J : CutTilt A.Cut), J.Uses (· ∈ s) → ∀ x, ∃ p ∈ s,
    A.payoff J x p = A.tiltSup J x

variable {F : TFun C R.B} {G : TFun C S.B} (m : BasedMap F G)

theorem keepsAt [R.Coherent] {X} (L : Form (F.bundle X).gen)
    (h : Repaid (m.sendForm L).rep (Set.range m.cut)) :
    m.KeepsAt L.rep := by
  refine Map.KeepsAt.of_payoff ?_
  intro J x
  let a := (m.giso X).hom
  have eq (p : (m.bundle L.rep).Cut) :
      (m.sendForm L).rep.payoff (J.refMap m.cut) x (a.push p) =
      (m.bundle L.rep).payoff (J.refMap m.g.sub) x p := by
    simp only [Bundle.payoff, CutTilt.refMap, List.map_map, Function.comp_def, BasedAddMap.cut]
    have hm : a.Monic := (m.giso X).hom_monic
    have hr v : rk (a.push v) = rk v := (len _).sb_push_monic hm v
    subst a
    simp only [← hm.push_inf,hr]
    rw [← Form.d,BasedAddMap.sendForm,Form.d_reframe_push,AddMap.form,Bundle.d_form]
  obtain ⟨_, ⟨p,rfl⟩,hp⟩ := h (J.refMap m.cut)
    ((J.uses_refMap ..).mpr fun _ _ => ⟨_,rfl⟩) x
  refine ⟨m.g.sub p,⟨p,rfl⟩,le_antisymm
    (le_iSup ((m.bundle L.rep).payoff (J.refMap m.g.sub) x) _) ?_⟩
  change iSup ((m.bundle L.rep).payoff (J.refMap m.g.sub) x) ≤ _
  apply iSup_le
  intro q
  rw [← eq, ← eq]
  rw [BasedAddMap.cut] at hp
  rw [hp]
  exact le_iSup ((m.sendForm L).rep.payoff _ _) _
theorem strong [R.Coherent] [S.Coherent] (hc : m.CutExact) {ι : Type}
    {l : ι → R.UnitForm} (hg : F.ExprGenerates l)
    (h : ∀ {X} (E : LineExpr ι X),
      Repaid (m.sendForm (E.eval F.toAF l)).rep (Set.range m.cut)) :
    m.Strong := by
  rw [Map.strong_iff_strongAt]
  intro A
  obtain ⟨X,E,he⟩ := hg.forms A.form
  let L := E.eval F.toAF l
  obtain ⟨B,i,p,hi,hp⟩ := (L.rep.interval_iff A).mp (by rw [L.form_rep]; exact he)
  have k : m.KeepsAt B := (keepsAt m _ (h E)).satMono hi
  exact (k.epic hp).strongAt hc
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
