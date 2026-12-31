module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Bino
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Watch

/-! # Mark a bare packet at zero yaw -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}

-- Station composites.
set_option backward.isDefEq.lazyProjDelta false


variable {p q : (bare x U F m).test.Packet}

section
variable (t a)
abbrev xray (p : (bare x U F m).test.Packet) : knot t U F a m := by
  refine ⟨⟨p.val.box,p.val.tag.width,p.val.tag.year,0⟩,?_⟩
  have h := p.2
  exact ⟨⟨⟨h.approaches,h.allowed,h.term⟩,h.usage,h.bound⟩,trivial⟩
end

lemma packet_width (lab : (bare x U F m).test.label p = (bare x U F m).test.label q) :
    p.val.tag.width = q.val.tag.width := by
  funext i
  by_cases hi : i ∈ F
  · exact congrFun lab ⟨i,hi⟩
  · rw [p.2.approaches.supports i hi, q.2.approaches.supports i hi]

lemma port_width (lab : (bare x U F m).test.label p = (bare x U F m).test.label q)
    (w : (x.scene U F m).seed.Obj) :
    (port U F m w p).tag.width = (port U F m w q).tag.width := by
  erw [port,port,Playbill.plate_width,Playbill.plate_width,packet_width lab]


lemma xray_label (t : Narrow x) (a : ℚ)
    (lab : (bare x U F m).test.label p = (bare x U F m).test.label q) :
    (t.bill U F a m).test.label (xray t a p) = (t.bill U F a m).test.label (xray t a q) := by
  change (XP.head F a).label p.val.tag.width 0 = (XP.head F a).label q.val.tag.width 0
  rw [packet_width lab]


variable [CastLaw] {n : ℕ} (pr : (t.bill U F a m).Stocked n)

include pr in
lemma xray_bino {w : (x.scene U F m).seed.Obj} {y} (l : BareLive p a w y) :
    Bino w y (xray t a p) :=
  bino pr _ _ rfl l

variable {c : Seal.Mode} {Y : Mint (bare x U F m).studio.heart}
    (v : Monocle t U F a m)
    (S : (bare x U F m).studio.Sightline F.cone c Y)

variable {w : (x.scene U F m).seed.Obj} {y : ℚ} {B : (x.venue U c F m).C.Obj}
  {f : B ⟶ ((x.scene U F m).gen c).obj w}


lemma watches_iff :
    Watches v S p f y ↔
      ∀ l : BareLive p a w y, PulseAt v S f l.white (xray_bino pr l).paid := by
  refine ⟨fun h l =>
      (indicator_iff ..).mp (h.indicator l _ (xray_bino pr l).yaw), fun h l => ?_⟩
  exact ⟨_, (xray_bino pr l).yaw, _, (indicator_iff ..).mpr (h l)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
