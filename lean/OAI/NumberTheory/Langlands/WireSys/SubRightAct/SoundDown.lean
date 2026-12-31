module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Bright
public import OAI.NumberTheory.Langlands.Answers
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShellLift
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.UnionOps

/-! # Answering in a bright subaction -/

public section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open ArithmeticIntersections Arith FundamentalCurve
open scoped Ac

variable {R : Arith} [R.NeutralTensor]
    {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {D : R.wires.SubRightAct G} {E : R.wires.SubRightAct H}

abbrev Answer (D : R.wires.SubRightAct G) (x : D.Spec) {X : R.N} (p q : R.wires.pred X) :=
  WireClass.all.Answer D.sub x (X := X) p q

variable {X : R.N} {p q : R.wires.pred X}

theorem Structured.answer (s : D.Structured) (h : D.Bright) (x : D.Pt) (hp : D.sub.mem p) :
    D.Answer x p (D.wsp x p) :=
  h.wsp (X := X) (p := p) (s.clear x) hp

theorem Bright.separated_of_shells [IntervalAPI] [HavePointCore] [IsTopologicalGroup G]
    (h : D.Bright) (sh : Shells h.act) : D.Separated where
  toEquicont := h.equicont
  maximal x _ := sh.maximal x.ng
  orbit x := by
    have e : (fun z => (z • x).toPoint) = (fun z => h.act z x.toPoint) := by
      funext z; exact h.actPoint z x.toPoint
    intro U ho
    rw [← Set.preimage_image_eq ((fun (z : G) => z • x) '' U) Pt.injective, ← Set.image_comp]
    apply IsOpen.preimage Pt.continuous_toPoint
    simp only [Function.comp_def,e]
    exact sh.open_orbit x.ng U ho
  ratio x := sh.ratio x.ng
  lift := sh.lift

variable [HaveRestricts]

omit [TopologicalSpace G] [TopologicalSpace H] in
theorem res_ng (le : E.sub ≤ D.sub) {x : D.Spec} (ng : ¬ (D.res E x).IsGeneric) :
    ¬ x.IsGeneric := by
  obtain ⟨m,e⟩ := res_map le
  rw [e] at ng
  exact fun g => ng (g.restrict m)

theorem surjective_res_ng (le : E.sub ≤ D.sub) (s : E.Separated) (y : E.Pt) :
    ∃ x : D.Pt, D.res E x = y := by
  obtain ⟨x,e⟩ := surjective_res le s y
  exact ⟨⟨x,res_ng le (e.symm ▸ y.ng)⟩,e⟩

theorem Bright.answer_under (h : D.Bright) (k : E.Bright) (le : E.sub ≤ D.sub)
    (hp : E.sub.mem p) (x : D.Spec) :
    E.Answer (D.res E x) p q ↔ D.Answer x p q := by
  exact h.answer_res k le hp

theorem Structured.of_le [ClearAPI] [IntervalAPI] (s : D.Structured)
    (h : D.Bright) (k : E.Bright) (e : E.Separated) (le : E.sub ≤ D.sub) :
    E.Structured := by
  have cl (x : E.Pt) : (E.sub.stage false).Clear x.toPoint := by
    obtain ⟨y,Y⟩ := surjective_res_ng le e x
    rw [← Y]
    apply k.rings_iff.mp
    intro X p hp
    exact ⟨_,(h.answer_under k le (X := X) (p := p) hp y).mpr (s.answer h y (le hp))⟩
  exact ⟨e,k.wspLaws cl,cl⟩

end OAI.NumberTheory.Langlands.WireSys.SubRightAct
