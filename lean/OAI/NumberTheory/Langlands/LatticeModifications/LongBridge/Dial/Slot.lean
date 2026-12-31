module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Get
public import OAI.NumberTheory.Langlands.Layer

import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.SbFactor

/-! Extracting the layer as an actual quotient map on the wheel. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

namespace Dial

open PIT Pulse Filter
open scoped ENNReal

variable [Serre.Available.{0}] {I : Type} {g : Fog I} (d : Dial g)
variable {s t : ℝ} {X Y : g.world}

variable {L M : BL (d.roll X)}

lemma exists_slot (R : BL.Layer L M) :
    ∃ f : Mor (d.get L).obj (d.ι R.obj),
      ∀ x, f x = R.cl (d.seed ((d.get L).incl x)) := by
  obtain ⟨t,h⟩ := R.regular
  let c := (d.get L).incl ≫ₐ d.clip X t
  let Z : d.D := ⟨c.range.obj,(d.short _).sub c.range.incl_monic⟩
  let i : Mor Z (win t (d.roll X)) := c.range.incl
  let p (z : El Z) := Pole.incl _ t (i z)
  have hp : Pole.Plot p := (Pole.plot_incl _ t).comp i
  have act x : Tube.eval t (d.seed ((d.get L).incl x)) = p (c.factor x) := by
    have : d.spot t ((d.get L).incl x) = i (c.factor x) := by
      change d.clip X t ((d.get L).incl x) = c.range.incl (c.factor x)
      rw [← Mor.seq_apply, ← Mor.seq_apply, c.factor_incl]
    rw [seed_eval, this]
  have mem x : d.seed ((d.get L).incl x) ∈ L := (d.get L).incl_mem x
  have he z : p z ∈ L.read t := by
    obtain ⟨x,rfl⟩ := c.factor_epic z
    exact ⟨_,mem x,act x⟩
  obtain ⟨f,hf⟩ := h hp he
  refine ⟨c.factor ≫ₐ d.ι.map f, ?_⟩
  intro x
  rw [Mor.seq_apply]
  exact (hf _ _ (mem x) (act x)).symm

def slot (R : BL.Layer L M) : Mor (d.get L).obj (d.ι R.obj) :=
  (d.exists_slot R).choose

lemma slot_apply (R : BL.Layer L M) x :
    d.slot R x = R.cl (d.seed ((d.get L).incl x)) :=
  (d.exists_slot R).choose_spec x

lemma slot_ker (R : BL.Layer L M) :
    (d.slot R).ker = (d.get L).incl.pull (d.get M) := by
  refine Sb.ext fun x => ?_
  rw [Mor.mem_ker, slot_apply]
  exact R.ker ((d.get L).incl_mem x)

variable {d}

lemma Flat.slot_epic (hx : d.Flat X) (l : L ≤ BL.base _) (R : BL.Layer L M) :
    (d.slot R).Epic := by
  intro y
  obtain ⟨u,hu,rfl⟩ := R.onto y
  obtain ⟨r,hr⟩ := detects L
  obtain ⟨s,hs⟩ := detects M
  obtain ⟨x,e⟩ := hx.dense (l hu) (max r s)
  have xl : x ∈ d.get L := (hr _ (le_max_left ..) _ _ e).mpr hu
  obtain ⟨v,rfl⟩ := Sb.mem_iff.mp xl
  refine ⟨v,?_⟩
  rw [slot_apply]
  refine (R.eq_iff xl hu).mpr ((hs _ (le_max_right r s) _ _ ?_).mpr (M.zero_mem))
  rw [map_sub, map_zero, e, sub_self]

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
