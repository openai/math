module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Orbit
public import OAI.NumberTheory.Langlands.WireSys.Sub.IsInclusion.Inclusion

/-!
# Quotients along inclusion of wire subsystems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [R.NeutralTensor]

namespace Sub

variable (U V : R.wires.Sub)

open Classical in
/-- The restriction across an inclusion of systems `U ≤ V`, uncompleted case. -/
def restrictSpec (x : Point (V.horiz false).R) : Point (U.horiz false).R :=
  if h : ∃ m : BasedMap (U.horiz false).F (V.horiz false).F, U.IsInclusion V m then
    x.restrict h.choose.toMap
  else Point.generic _

/-- There is an inclusion and point restriction is independent of the lift. -/
structure Restricts : Prop where
  exists_inclusion :
    ∃ m : BasedMap (U.horiz false).F (V.horiz false).F, U.IsInclusion V m
  eq_restrict {m : BasedMap (U.horiz false).F (V.horiz false).F} :
    U.IsInclusion V m → U.restrictSpec V = Point.restrict m.toMap

theorem Restricts.le {U V : R.wires.Sub} (h : U.Restricts V) : U ≤ V :=
  h.exists_inclusion.choose_spec.le

@[fun_prop] theorem continuous_restrictSpec : Continuous (U.restrictSpec V) := by
  unfold restrictSpec
  split
  · exact Point.continuous_restrict _
  · exact continuous_const

end Sub

namespace SubRightAct

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (D : R.wires.SubRightAct G) (E : R.wires.SubRightAct H)

/-- A quotient via restriction, along a homomorphism onto `H`. -/
structure QuotientPoints (q : G →* H) : Prop extends E.sub.Restricts D.sub where
  surjective : Function.Surjective q
  spec {m : BasedMap (E.sub.horiz false).F (D.sub.horiz false).F} :
    E.sub.IsInclusion D.sub m → D.SpecQuotient E q m.toMap

namespace QuotientPoints

variable {D E} {q : G →* H} (h : D.QuotientPoints E q)

include h

theorem isGeneric_iff (x : D.Spec) :
    (E.sub.restrictSpec D.sub x).IsGeneric ↔ x.IsGeneric := by
  obtain ⟨_,hm⟩ := h.exists_inclusion
  rw [h.eq_restrict hm]
  exact (h.spec hm).isGeneric_iff _

theorem onto : Function.Surjective (E.sub.restrictSpec D.sub) := by
  obtain ⟨_,hm⟩ := h.exists_inclusion
  rw [h.eq_restrict hm]
  exact (h.spec hm).onto

theorem equivariant (x : D.Spec) (z : G) :
    E.sub.restrictSpec D.sub (D.actPoint z x) = E.actPoint (q z) (E.sub.restrictSpec D.sub x) := by
  obtain ⟨_,hm⟩ := h.exists_inclusion
  rw [h.eq_restrict hm]
  exact (h.spec hm).equivariant ..

theorem fiber {x y : D.Spec} (e : E.sub.restrictSpec D.sub x = E.sub.restrictSpec D.sub y) :
    ∃ z, q z = 1 ∧ D.actPoint z x = y := by
  obtain ⟨_,hm⟩ := h.exists_inclusion
  rw [h.eq_restrict hm] at e
  exact (h.spec hm).fiber e

def restrict (x : D.Pt) : E.Pt :=
  ⟨E.sub.restrictSpec D.sub x, (h.isGeneric_iff _).not.mpr x.ng⟩

theorem restrict_eq {m : BasedMap (E.sub.horiz false).F (D.sub.horiz false).F}
    (hm : E.sub.IsInclusion D.sub m) :
    h.restrict = (h.spec hm).restrict :=
  funext fun x => Pt.injective (congrFun (h.eq_restrict hm) x)

@[fun_prop] theorem continuous_restrict : Continuous h.restrict :=
  Pt.embedding.isInducing.continuous_iff.mpr
    ((Sub.continuous_restrictSpec ..).comp Pt.continuous_toPoint)

theorem smul (z : G) (x : D.Pt) : h.restrict (z • x) = q z • h.restrict x :=
  Pt.injective (h.equivariant ..)

theorem surjective_restrict : Function.Surjective h.restrict := by
  obtain ⟨_,hm⟩ := h.exists_inclusion
  rw [h.restrict_eq hm]
  exact (h.spec hm).surjective_restrict

theorem fiber_restrict {x y : D.Pt} (e : h.restrict x = h.restrict y) :
    ∃ z, q z = 1 ∧ z • x = y := by
  obtain ⟨_,hm⟩ := h.exists_inclusion
  rw [h.restrict_eq hm] at e
  exact (h.spec hm).fiber_restrict e

theorem stabilizer (x : D.Pt) {w : H}
    (hw : w • h.restrict x = h.restrict x) :
    ∃ z, q z = w ∧ z • x = x := by
  obtain ⟨_,hm⟩ := h.exists_inclusion
  rw [h.restrict_eq hm] at hw
  exact (h.spec hm).stabilizer h.surjective x hw

end QuotientPoints
end SubRightAct
end OAI.NumberTheory.Langlands.WireSys

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

/-- Restriction along any horizontal inclusion. -/
class HaveRestricts : Prop where
  restricts {R : Arith} [R.NeutralTensor] {U V : R.wires.Sub} :
    U ≤ V → U.Restricts V
  refl {R : Arith} [R.NeutralTensor] (U : R.wires.Sub) :
    U.restrictSpec U = id
  trans {R : Arith} [R.NeutralTensor] {U V W : R.wires.Sub} :
    U ≤ V → V ≤ W → ∀ x, U.restrictSpec V (V.restrictSpec W x) = U.restrictSpec W x
  realize {R : Arith} [R.NeutralTensor] {U V : R.wires.Sub} :
    U ≤ V → ∀ x : Point R, U.restrictSpec V (x.restrict (V.horiz false).realize.toMap) =
      x.restrict (U.horiz false).realize.toMap

end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct.Structured

open ArithmeticIntersections FundamentalCurve

variable {R : Arith} [R.NeutralTensor] [HaveRestricts]
  {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {D : R.wires.SubRightAct G} {E : R.wires.SubRightAct H}
  (h : D.Structured) (h' : E.Structured) (le : E.sub ≤ D.sub)
  {X} {p q : R.wires.pred X}

include h h' le

theorem wspGap_restrictSpec (x : D.Spec) (hp : E.sub.mem p) (hq : E.sub.mem q) :
    E.wspGap (E.sub.restrictSpec D.sub x) p q = D.wspGap x p q := by
  obtain ⟨x,rfl⟩ := h.lift (D.sub.horiz false).realize.toMap x
  rw [HaveRestricts.realize le]
  exact (h'.restrict_gap x hp hq).trans (h.restrict_gap x (le hp) (le hq)).symm

theorem wsp_restrict {x : D.Pt} {y : E.Pt}
    (e : E.sub.restrictSpec D.sub x.toPoint = y.toPoint) (hp : E.sub.mem p) :
    E.wsp y p = D.wsp x p := by
  let q := E.wsp y p
  have hc := h'.wsp_clear y hp
  have hq : E.sub.mem q := h'.wsp_mem y hp
  suffices dist (D.wsp x q) (D.wsp x p) = 0 from
    (h.wsp_fixed x hc).symm.trans (dist_eq_zero.mp this)
  rw [dist_eq_rdist,rdist,h.wsp_gap x (le hq) (le hp),h.wsp_gap x (le hp) (le hq),
      ← h.wspGap_restrictSpec h' le _ hq hp, ← h.wspGap_restrictSpec h' le _ hp hq, e,
      ← h'.wsp_gap y hq hp, ← h'.wsp_gap y hp hq, h'.wsp_fixed y (p := q) hc]
  simp [q]

end OAI.NumberTheory.Langlands.WireSys.SubRightAct.Structured
