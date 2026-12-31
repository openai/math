module

public import OAI.NumberTheory.Langlands.Answers
public import OAI.NumberTheory.Langlands.PointQuotient
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActQuotient

/-!
# Spin on the full wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open ArithmeticIntersections Arith FundamentalCurve

variable {R : Arith} [R.NeutralTensor]
  {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  (D : R.wires.SubRightAct G) (E : R.wires.SubRightAct H)

structure Bright : Prop extends WireClass.all.Spin D

theorem bright {G : Type} [Group G] [TopologicalSpace G] (D : R.wires.SubRightAct (TimeGroup G))
    [ResolutionAPI false] [RegularResolutionAPI] [BasedTestAPI] [BasedLiftAPI false]
    (r : D.sub.Regular) (s : D.ScalesDegree) (c : D.IsContinuous) :
    D.Bright := ⟨WireClass.all.spin D r s c⟩

/-- Point restriction (when `E.sub ≤ D.sub`). -/
abbrev res : D.Spec → E.Spec := E.sub.restrictSpec D.sub

omit [TopologicalSpace G] [TopologicalSpace H] in
@[fun_prop] theorem continuous_res : Continuous (D.res E) :=
  Sub.continuous_restrictSpec ..

variable {D E}

section

variable [HaveRestricts] (le : E.sub ≤ D.sub)
include le

omit [TopologicalSpace G] [TopologicalSpace H] in
theorem res_map : ∃ m : Map (E.sub.horiz false).R (D.sub.horiz false).R,
    D.res E = Point.restrict m := by
  have h := HaveRestricts.restricts le
  obtain ⟨_,hm⟩ := h.exists_inclusion
  exact ⟨_,h.eq_restrict hm⟩

omit [TopologicalSpace G] [TopologicalSpace H] in
theorem monotone_res : Monotone (D.res E) := by
  obtain ⟨_,e⟩ := res_map le
  rw [e]
  exact Point.monotone_restrict _

omit [TopologicalSpace G] in
theorem surjective_res (k : E.Separated) : Function.Surjective (D.res E) := by
  obtain ⟨_,e⟩ := res_map le
  rw [e]
  exact k.lift _

end

namespace Bright

variable (h : D.Bright) (k : E.Bright) {X} {p q : R.wires.pred X}

include h

theorem valid_horiz : (D.sub.horiz false).Valid false :=
  h.good.toValid

theorem gap_bound (x : D.Spec) (hp : D.sub.mem p) (hq : D.sub.mem q) :
    D.wspGap x p q ≤ gap p q := by
  have a := h.shade_le x (X := X) (p := p) (q := q) hp hq
  exact a

theorem down (hp : D.sub.mem p) : D.descend p =
    (D.sub.horiz false).cut ⟨p,hp⟩ := by
  apply (WireClass.all.display D.sub (X := X)).injective
  have g := h.show_own (X := X) (p := p) hp
  exact g.trans (h.valid_horiz.realize_cut ⟨p,hp⟩).symm

include k in
theorem gap_res [HaveRestricts] (le : E.sub ≤ D.sub)
    (x : D.Spec) (hp : E.sub.mem p) (hq : E.sub.mem q) :
    E.wspGap (D.res E x) p q = D.wspGap x p q := by
  obtain ⟨m,hm⟩ := (HaveRestricts.restricts le).exists_inclusion
  have e {p : R.wires.pred X} (hp : E.sub.mem p) : m.cut (E.descend p) = D.descend p := by
    erw [k.down hp, hm.cut, h.down (le hp)]
    rfl
  have vis (p : R.wires.pred X) :
      ((E.sub.horiz false).bundle X).Visible (E.descend p) := by
    have := k.see (X := X) (WireClass.all.own E.sub (X := X) p)
    exact this
  have b := m.spGap_cut m.ranked x (vis p) (vis q)
  rw [e hp, e hq] at b
  rw [res, (HaveRestricts.restricts le).eq_restrict hm]
  exact b

variable [IntervalAPI]

theorem gap_act (z : G) (x : D.Spec) (hp : D.sub.mem p) (hq : D.sub.mem q) :
    D.wspGap (D.actPoint z x) p q = D.wspGap x (D.eval z p) (D.eval z q) := by
  rw [h.actPoint]
  have := h.shade_act z x (X := X) (p := p) (q := q) hp hq
  exact this

theorem gap_ext {x y : D.Spec}
    (e : ∀ ⦃X⦄ ⦃p q : R.wires.pred X⦄, D.sub.mem p → D.sub.mem q →
      D.wspGap x p q = D.wspGap y p q) : x = y := by
  apply h.shade_ext
  intro X p q hp hq
  have := e (X := X) (p := p) (q := q) hp hq
  exact this


variable [HaveRestricts]
include k

theorem res_act (le : E.sub ≤ D.sub) (z : G) (w : H)
    (e : ∀ ⦃X⦄ ⦃p : R.wires.pred X⦄, E.sub.mem p → D.eval z p = E.eval w p)
    (x : D.Spec) :
    D.res E (D.actPoint z x) = E.actPoint w (D.res E x) := by
  apply k.gap_ext
  intro X p q hp hq
  rw [h.gap_res k le _ hp hq, k.gap_act _ _ hp hq,
    h.gap_res k le _ (E.eval_mem ..) (E.eval_mem ..),
    h.gap_act _ _ (le hp) (le hq), e hp, e hq]

theorem quotient {f : G →* H} (qa : D.QuotientAction E f) (s : E.Separated)
    (fiber : ∀ x y, D.res E x = D.res E y → ∃ z, f z = 1 ∧ D.actPoint z x = y) :
    D.QuotientPoints E f := by
  have r := HaveRestricts.restricts qa.sub_le
  refine ⟨r, qa.surjective, ?_⟩
  intro m hm
  have e : D.res E = Point.restrict m.toMap := r.eq_restrict hm
  constructor
  · rw [← e]
    exact surjective_res qa.sub_le s
  · intro x z
    rw [← e]
    exact h.res_act k qa.sub_le z (f z) (fun _ _ hp => qa.eval z hp) x
  · rw [← e]
    exact fiber _ _

end Bright
end OAI.NumberTheory.Langlands.WireSys.SubRightAct
