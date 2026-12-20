/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Keel.Heading
public import OAI.NumberTheory.RankCircuits.Assembly.Boot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink


variable {s : Slot}

lemma taut_needle (h : Needle s) : taut s := by
  constructor
  · xtrop only [h,h.good,h.tiny]
  · xtrop only [h.tiny]

lemma taut_limp (h : Limp s) : taut s := by
  unfold taut
  xtrop only [h]

lemma charge_up {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
    {V : C.Obj} {V' : HPrime → H.Obj}
    {a : w.Bundle V V'} {P Q : V.unitView.Pt} {e c d}
    (h : Gauge a P Q e c) (m : c ≤ d) : Gauge a P Q e d := by
  intro k p; obtain ⟨u,Z,f,v,t,g⟩ := h k p
  exact ⟨u,Z,f,v,t,g.mono m⟩

lemma faces_zero {S : NSA.Obj.{0}} (s : Slot) : faces s (0 : Shift S) 0 := by
  intro i; rw [show phase s.a ((0 : Shift S) i) = std 0 from by standardize; simp]; trop

variable [PlaceAPI] {z : Archive} (F : Cab z)

lemma tack_rod (s : Slot) (p : Param) (u : ℝ) :
    tack F s (std p) (iconst _ (aim s u)) (pullX s (p.θ - u)) = F.frame s u p := by
  unfold Cab.frame Cab.orbit Cab.move
  rw [show std (p.shear (-u)) = HParam.shear (std p) (std (-u)) from by standardize; rfl,
    Cab.lamp_shear,
    show (HParam.shear (std p) (std (-u))).θ = std (p.θ - u) by standardize; rfl]
  rfl


lemma tack_orbit (g : s.Good gS) (p : Param) :
    tack F s (std p) 0 (pullX s p.θ) = F.orbit s (std p) := by
  rw [tack_nil F g,Cab.orbit,
    show HParam.θ (std p) = std p.θ from by standardize; rfl]
  rfl

theorem gauges [Keeps z] [SQ.Passage] [SQ.PassagePlus]
    (pas : F.PAS) (port : F.PortEnd) : F.Gauges where
  needle {s} h u p e he := by
    have a := taut_needle h
    have v := phase_aim h u
    have b : faces s (iconst z.Spect (aim s u)) u := by
      intro; rw [iconst_apply]; exact v
    have j := gauge pas port a p (.zero F a.1.good)
      (.const F a.1.good (by xtrop only [v]))
      (faces_zero s) b p.θ p.θ (p.θ-u) he
    rw [tack_orbit F a.1.good,tack_rod] at j
    exact charge_up j (by simpa [tab] using he.le)
  limp {s} h := by
    have a := taut_limp h
    refine ⟨fun j => 2 * coarseK z.E ^ 2 * j, fun p e he => ?_⟩
    have b := Rig.zero F a.1.good
    have j := gauge pas port a p b b (faces_zero s) (faces_zero s) p.θ 0 p.θ he
    rw [tack_orbit F a.1.good,tack_nil F a.1.good,
      show pullX s 0 = (0 : Paint z.Spect) from by standardize; funext; simp,
      puff_zero F a.1.good,one_smul] at j
    exact charge_up j (by simpa [tab] using tab_limp z p he)
