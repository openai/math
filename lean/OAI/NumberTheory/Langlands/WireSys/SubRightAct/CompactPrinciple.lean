module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitsCompactAPI
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Dynamics

/-!
# Compact principle

Sufficient inputs for orbit uniqueness in the calibrated situation.
Pass up along spectrum quotients.
-/

public section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open ArithmeticIntersections Arith FundamentalCurve

variable {B : Base} [B.R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G]

/-- Compact orbits are exactly the images from the designated places,
one per place, with expected periods. -/
structure CompactPrinciple (B : Base) [B.R.NeutralTensor]
    (D : B.R.wires.SubRightAct (TimeGroup G)) : Prop where
  transitive (v) (a b : (B.compact v).Eval) :
    ∃ z, D.actPoint z (D.tan a) = D.tan b
  period (v) (a : (B.compact v).Eval) (t) :
    t ∈ (Place.ratEquiv.symm v).times ↔
      ∃ z, D.actPoint z (D.tan a) = D.tan a ∧ z.1.toAdd = t
  exhaustive (x : D.Pt) : IsCompact (MulAction.orbit (TimeGroup G) x) →
    ∃ v, ∃ a : (B.compact v).Eval, x.toPoint = D.tan a

variable {D : B.R.wires.SubRightAct (TimeGroup G)}
    {H : Type} [Group H] [TopologicalSpace H]
    {E : B.R.wires.SubRightAct (TimeGroup H)}
    {q : TimeGroup G →* TimeGroup H}
    {m : Map (E.sub.horiz false).R (D.sub.horiz false).R}
    (h : SpecQuotient D E q m) (hq : Function.Surjective q)

include h hq

variable [EvalPointKit B.R] [SlopeTensor B.R] [TotalOnKit B.R] [HavePointCore]

theorem CompactPrinciple.lift (hc : CompactPrinciple B E)
    (ht : ∀ z, (q z).1 = z.1)
    (hm : ∀ v (a : (B.compact v).Eval), (D.tan a).restrict m = E.tan a)
    (hd : ∀ v, D.Calibrated (B.compact v)) : CompactPrinciple B D where
  transitive v a b := by
    obtain ⟨w, hw⟩ := hc.transitive v a b
    obtain ⟨z, rfl⟩ := hq w
    have he : (D.actPoint z (D.tan a)).restrict m = (D.tan b).restrict m := by
      rw [h.equivariant, hm, hm, hw]
    obtain ⟨u, -, hu⟩ := h.fiber he
    exact ⟨_, (D.actPoint_mul ..).trans hu⟩
  period v a t := by
    rw [hc.period v a t, ← hm v a]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, rfl, hz⟩ := h.stabilizer hq ((hd v).pt a) (w := w) (Pt.injective hw)
      exact ⟨z, congrArg Pt.toPoint hz, by rw [ht]⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨q z, by rw [← h.equivariant, hz], by rw [ht]⟩
  exhaustive x hx := by
    have he : IsCompact (MulAction.orbit (TimeGroup H) (h.restrict x)) := by
      have he : h.restrict '' MulAction.orbit (TimeGroup G) x =
          MulAction.orbit (TimeGroup H) (h.restrict x) := by
        ext y
        constructor
        · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
          exact ⟨_, (h.smul ..).symm⟩
        · rintro ⟨w, rfl⟩
          obtain ⟨z, rfl⟩ := hq w
          exact ⟨_, ⟨z, rfl⟩, h.smul ..⟩
      rw [← he]
      exact hx.image h.continuous_restrict
    obtain ⟨v, a, he⟩ := hc.exhaustive _ he
    obtain ⟨z, -, hz⟩ := h.fiber ((hm v a).trans he.symm)
    obtain ⟨b, hb⟩ := (hd v).smul_pt z a
    exact ⟨v, b, hz.symm.trans (congrArg Pt.toPoint hb.symm)⟩

end OAI.NumberTheory.Langlands.WireSys.SubRightAct
