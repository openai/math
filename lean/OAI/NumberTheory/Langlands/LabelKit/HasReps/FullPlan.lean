module

public import OAI.NumberTheory.Langlands.ALab.Plan.Wire
import Mathlib.Algebra.Group.TransferInstance

/-!
# Full plans

Choose a single small set of atomic labels that lets us represent
every additive label by a wire, whenever the kit is essentially small.
The base and labels do not depend on the choice of negligible objects.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LabelKit.HasReps

open Lab

variable {K : LabelKit}

/-- A small collection representing every additive label. -/
public structure Skeleton (K : LabelKit) where
  Base : Type
  lab : Base → ALab K
  cover (A : ALab K) : ∃ (i : Base) (e : lab i ≃+ A), (lab i).lab.IsMap A.lab e

-- Allowed additive structures on a given label.
structure Law (L : Lab K) where
  [grp : AddCommGroup L]
  plus : IsMap (L.prod L) L (fun x => x.1 + x.2)
  minus : IsMap L L (fun x => -x)

def Law.label {L : Lab K} (s : Law L) : ALab K :=
  @ALab.mk K L L.str s.grp s.plus s.minus

theorem hasSkeleton (h : K.HasReps) : Nonempty (Skeleton K) := by
  obtain ⟨I, l, hl⟩ := h
  refine ⟨Σ i, Law (l i), fun v => v.2.label, fun A => ?_⟩
  obtain ⟨i, ⟨g⟩⟩ := hl A.lab
  let t := g.symm.toEquiv
  let s : Law (l i) :=
    { grp := t.addCommGroup
      plus := g.isMap.comp (((g.symm.prod g.symm).isMap).fst_comp.add A
        ((g.symm.prod g.symm).isMap).snd_comp)
      minus := g.isMap.comp (g.symm.isMap.neg A) }
  exact ⟨⟨i, s⟩, t.addEquiv, g.symm.isMap⟩

variable (h : K.HasReps) (N : ALab.Nulls K)

public opaque skeleton (h : K.HasReps) : Skeleton K := Classical.choice h.hasSkeleton

/-- Full plan with prescribed negligible labels. -/
@[expose, instance_reducible] public def plan : ALab.Plan K :=
  ⟨h.skeleton.Base, h.skeleton.lab, N⟩

public theorem full_plan : (h.plan N).Full := by
  intro A
  obtain ⟨i, e, he⟩ := h.skeleton.cover A
  exact ⟨(h.plan N).atom i, e, he⟩

/-- A choice of wire on the full plan. -/
public def wire (A) : (h.plan N).Wire A := (h.full_plan N).wire A

end OAI.NumberTheory.Langlands.LabelKit.HasReps
