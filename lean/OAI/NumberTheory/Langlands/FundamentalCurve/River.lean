module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitsRoll
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic

/-! Windows on descendant systems. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower Level WireClass Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {W : WireClass B.R} {U : B.R.wires.Sub}

theorem WireClass.continuous_by_entry {v} (he : Continuous (W.entry U v))
    {A : Type*} [TopologicalSpace A] {f : W.locus U v × A → ℝ}
    (h : Continuous fun p : (B.compact v).Eval × A =>
      f (⟨_,p.1,rfl⟩,p.2)) :
    Continuous f := by
  let j (e) : W.locus U v := ⟨_,e,rfl⟩
  have c : Continuous j := he.subtype_mk _
  have s : Function.Surjective j := by rintro ⟨_,e,rfl⟩; exact ⟨e,rfl⟩
  have p := c.isProperMap.prodMap (isProperMap_id (X := A))
  exact (p.isClosedMap.isQuotientMap p.continuous
    (s.prodMap Function.surjective_id)).continuous_iff.mpr h

namespace Carriage

open Langlands

variable (D : Carriage T W U)

theorem generic_q (x) : (D.q x).IsGeneric ↔ x.IsGeneric := by
  let y := Point.generic B.R
  let z := T.D.restrictSpec y
  have g : z.IsGeneric := Point.isGeneric_generic.restrict _
  have k : (D.q z).IsGeneric := (D.commute y).symm ▸ Point.isGeneric_generic.restrict _
  constructor
  · intro hx
    obtain ⟨u,-,rfl⟩ := (D.fiber z x).mp
      ((Point.isGeneric_iff.mp k).trans (Point.isGeneric_iff.mp hx).symm)
    exact (T.D.actPoint_isGeneric_iff ..).mpr g
  · intro hx
    rw [Point.isGeneric_iff.mp hx, ← Point.isGeneric_iff.mp g]
    exact k

local notation "L" => full (T := T)

variable [B.Valid] [T.Valid] [HaveCompact]

theorem q_compactPt (v e) :
    D.q ((L).compactPt v e).point = W.entry U v e :=
  (congrArg D.q ((L).point_compactPt v e)).trans (D.q_entry v e)

theorem locus_iff (x) (v) : x ∈ WireClass.all.locus T.D.sub v ↔
    ∃ y : (L).CompactPt, y.label = v ∧ y.point = x := by
  constructor
  · rintro ⟨e,rfl⟩
    exact ⟨_, (L).label_compactPt v e, (L).point_compactPt v e⟩
  · rintro ⟨y,rfl,rfl⟩
    refine ⟨y.eval, ((L).point_compactPt ..).symm.trans ?_⟩
    rw [y.compactPt_eval]

theorem act_locus {x v} (hx : x ∈ WireClass.all.locus T.D.sub v) (z : T.Z) :
    T.D.actPoint z x ∈ WireClass.all.locus T.D.sub v := by
  obtain ⟨y,rfl,rfl⟩ := (locus_iff ..).mp hx
  exact (locus_iff ..).mpr ⟨_, y.label_smul z, rfl⟩

theorem locus_q (x v) :
    D.q x ∈ W.locus U v ↔ x ∈ WireClass.all.locus T.D.sub v := by
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨g,-,rfl⟩ := (D.fiber ..).mp ((D.q_entry ..).trans h)
    exact act_locus ⟨e,rfl⟩ _
  · rintro ⟨e,rfl⟩
    exact ⟨e,(D.q_entry ..).symm⟩

variable [ResolutionAPI false] [TowerCompletionAPI]
    [BasedLiftAPI false] [BasedUniqueAPI] [TraceKit B.R]

section
variable {j : RailMap T W U} (k : W.within_all.Includes D.sub j)

include k

theorem tilt {z i} (h : W.Rolls T U z i)
    (x : (L).CompactPt) (X s) :
    x.trace (j.c (i.c X)) (z.scale*s) =
      z.scale * ((show (L).Z from z) • x).trace (j.c X) s := by
  refine Eq.trans ?_ (x.trace_translate z (j.c X) s)
  exact x.eval.trace_iso ((L).horiz false |>.realize.c.iso ((D.square k h).some.c.app X)) _

omit [TowerCompletionAPI] [BasedLiftAPI false] in
theorem length_of_entry (v) (e : (B.compact v).Eval) (X s) :
    e.trace ((W.journal U).realize.c X) s =
      ((L).compactPt v e).trace (j.c X) s :=
  (e.trace_iso ((k.commutes.some.c.app X).symm) s).trans ((L).trace_compactPt ..).symm

theorem length_q (x : (L).CompactPt) (X s) :
    W.length U x.label (D.q x.point) X s = x.trace (j.c X) s := by
  have hx := (D.locus_q ..).mpr ((locus_iff ..).mpr ⟨x,rfl,rfl⟩)
  obtain ⟨g,hg,e⟩ := (D.fiber ..).mp ((D.q_compactPt ..).trans (W.view_spec U hx))
  refine (D.length_of_entry k ..).trans ?_
  have t := D.tilt k (D.rolls_fixed hg) ((L).compactPt x.label (W.view U _ (D.q x.point))) X s
  rw [show (show (L).Z from (1,g)) • (L).compactPt x.label (W.view U _ (D.q x.point)) = x from
      CompactPt.point_injective e,
    show TimeGroup.scale (1,g) = 1 by simp [TimeGroup.scale], one_mul, one_mul] at t
  exact t

end

theorem laws [HaveSpectrum] : D.Laws := by
  obtain ⟨j,k⟩ := W.within_all.inclusion D.sub
  have l (v) (y : (L).CompactPt) (hy : y.label = v) (X s) :
      W.length U v (D.q y.point) X s = y.trace (j.c X) s :=
    hy ▸ D.length_q k y X s
  have le (v e X s) :
      W.length U v (W.entry U v e) X s = ((L).compactPt v e).trace (j.c X) s := by
    rw [← D.q_compactPt]
    exact l _ _ ((L).label_compactPt ..) _ _
  have c (v) : Continuous (W.entry U v) :=
    (D.cont.comp (CompactPt.continuous_point.comp ((L).continuous_compactPt v))).congr
      (D.q_compactPt v)
  have a {z} (hz : W.Available T U z) (x) :
      D.act z (D.q x) = D.q (T.D.actPoint z x) :=
    D.act_q_roll (D.roll hz).choose_spec x
  refine ⟨D.roll, a, ?_, D.coords, D.generic_q, D.locus_q, ?_, ?_, c,
    fun v e X s => (le v e X s).trans (D.length_of_entry k ..).symm, ?_, ?_⟩
  · intro z hz
    exact (D.cont.isClosedMap.isQuotientMap D.cont D.surj).continuous_iff.mpr
      ((D.cont.comp (continuous_const.actPoint _ continuous_id)).congr fun x => (a hz x).symm)
  · rintro x v ⟨e,rfl⟩
    rw [← D.q_compactPt, D.generic_q]
    exact ((L).compactPt v e).pt.ng
  · intro z hz v x hx
    obtain ⟨x,rfl⟩ := D.surj x
    rw [a hz,D.locus_q]
    exact act_locus ((D.locus_q ..).mp hx) _
  · intro v X
    exact continuous_by_entry (c v)
      ((((L).continuous_trace (j.c X)).comp ((((L).continuous_compactPt v).comp
        continuous_fst).prodMk continuous_snd)).congr fun _ => (le ..).symm)
  · intro v x hx z i h X s
    obtain ⟨x,rfl⟩ := D.surj x
    obtain ⟨y,rfl,rfl⟩ := (locus_iff ..).mp ((D.locus_q ..).mp hx)
    let z' : (L).Z := z
    rw [D.act_q_roll h,l _ y rfl]
    erw [l _ _ (y.label_smul z')]
    exact D.tilt k h ..

end Carriage
end OAI.NumberTheory.Langlands.FundamentalCurve
