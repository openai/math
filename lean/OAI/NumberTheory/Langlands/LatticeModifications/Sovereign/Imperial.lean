module

public import OAI.NumberTheory.Langlands.LatticeModifications.Earnings
public import OAI.NumberTheory.Langlands.LatticeModifications.Decorum
public import OAI.NumberTheory.Langlands.LatticeModifications.Sovereign.Raise
public import OAI.NumberTheory.Langlands.LatticeModifications.Headwaters

/-!
# Imperial summits

All the properties desired of a sovereign in one place.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sovereign

open Wall

variable [Vent] [Flume]

structure Imperial (b : Sovereign) : Prop where
  reigns : b.Reigns
  vantage : b.Vantage
  proper : b.Proper
  prosperous : b.Prosperous
  headwaters : b.Headwaters

variable {b : Sovereign}

lemma Imperial.optics (h : b.Imperial) : b.Optics :=
  fun a => (h.prosperous a).reads

lemma Imperial.raise (h : b.Imperial) (μ : Threshold) : (b.raise μ).Imperial where
  reigns := h.reigns.raise μ
  vantage a := h.vantage a.1
  proper a := h.proper a.1
  prosperous a := h.prosperous a.1
  headwaters a := h.headwaters a.1

lemma imperial (r : b.Reigns) (d : b.Proper) (e : b.Prosperous) (w : b.Headwaters) :
    b.Imperial :=
  ⟨r,fun a => (e a).revered,d,e,w⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sovereign
