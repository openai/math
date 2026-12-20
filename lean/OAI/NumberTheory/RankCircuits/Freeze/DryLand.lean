module

public import OAI.NumberTheory.RankCircuits.Freeze.SeaLevel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

variable [PlaceAPI]
variable [Rails]
variable [z.Ukulele] [z.Printer] [z.Airtime]
variable [z.Weld] [z.RichHarp]

set_option linter.unusedSectionVars false

namespace Cruise
variable (R : Cruise z) (l : Low s) {a : Bay}

/-- Projected point, target of VF delivery. -/
def land (p : Pano z) := (office z l).P (R.fore l p)

variable {R} {p q : Pano z} {m n : Move}

theorem Accepts.sails {R : Cruise z} {p : Pano z} {m} (h : R.Accepts p m) {u}
    (b : NS u) : R.Sailed (p.chamber u) m :=
  ⟨h.1.pan_chamber b, by rw [HPanel.panel_chamber]; exact h.2⟩

namespace Geometry
variable (h : R.Geometry)
include h

theorem reached {x y} (m₁ : R.Sailed x m) (m₂ : R.Sailed y n) :
    ((R.reached l x m).d (R.reached l y n)).val =ₐ[2] hdist x y := by
  unfold Cruise.reached; rw [(R.C.insert s).d]; exact h.looks l m₁ m₂

/-- All sailed flags, already isometric in Sharp. -/
theorem sharp (v : R.Valid a) (m₁ : R.Accepts p m) (m₂ : R.Accepts q n) :
    ((z.motion m (R.pair p)).d (z.motion n (R.pair q))).val =ₐ[2] hdist p q := by
  have e := h.looks low0_low (m₁.sails (u:=0) (ns_std _)) (m₂.sails (u:=0) (ns_std _))
  rw [HPanel.hdist_chamber,R.look_zero,R.look_zero] at e
  have x := v.exposed low0_low m₁.1
  have y := v.exposed low0_low m₂.1
  have r := (Archive.exposed_motion _ x m).d (Archive.exposed_motion _ y n)
  unfold Archive.motion at *
  rw [x.onto_perm,y.onto_perm] at r
  unfold Archive.poolMotion at e
  rtrop only [r,e]

theorem bow (v : R.Valid a) (np : NS p) (nq : NS q) :
    ((R.bow p).d (R.bow q)).val =ₐ[2] hdist p q :=
  h.sharp v (R.accepts np) (R.accepts nq)

variable {l} {c : gS.R}

omit h in
private theorem stretch {A B : (z.Pool s).Pt}
    (h : ∀ ε : ℝ, 0 < ε → ∃ A' B',
      (A.d A').val < std ε ∧ (B.d B').val < std ε ∧
      ((office z l).P A').d ((office z l).P B') =ₐ[2] A'.d B') :
    ((office z l).P A).d ((office z l).P B) =ₐ[2] A.d B := by
  suffices (((office z l).P A).d ((office z l).P B) - A.d B).val ≺ 1 by
    rtrop only [this]
  rw [much_iff_std]
  intro ε pos
  obtain ⟨A',B',x,y,e⟩ := h (ε/16) (by positivity)
  have t : 0 < std ε := by standardize; assumption
  have u : std (ε/16) = std ε / 16 := by standardize; rfl
  rtrop only [t,u,x,y,e,A.abs_d_sub_pair A' B B',(office z l).d A A',(office z l).d B B',
    ((office z l).P A).abs_d_sub_pair ((office z l).P A') ((office z l).P B) ((office z l).P B')]

theorem retained (f : R.Placid l c) {x y} (m₁ : R.Sailed x m) (m₂ : R.Sailed y n) :
    ((office z l).P (R.reached l x m)).d ((office z l).P (R.reached l y n)) =ₐ[2]
      (R.reached l x m).d (R.reached l y n) := by
  apply stretch
  intro ε pos
  have pick {x m} (w : R.Sailed x m) :
      ∃ p ∈ (playbill z.E).banks, ∃ u, R.Sailed p.h u ∧
        ((R.reached l x m).d (R.reached l p.h u)).val < std ε := by
    obtain ⟨q,a⟩ := w.1
    obtain ⟨p,b,d⟩ := Metric.mem_closure_iff.mp ((playbill z.E).dense q)
      (ε/2) (by positivity)
    have k := R.sailed (x:=p.h) (ns_std _)
    refine ⟨p,b,_,k,?_⟩
    have e : hdist (std q) p.h < std ε / 2 := by
      standardize; assumption
    have t : 0 < std ε := by standardize; assumption
    trop only [h.reached l w k,a.hdist,e,t,hdist_triangle x (std q) p.h]
  obtain ⟨p,b,u,su,d⟩ := pick m₁
  obtain ⟨q,c,v,sv,e⟩ := pick m₂
  exact ⟨_,_,d,e,f.keeps h b c su sv⟩

theorem dry (v : R.Valid a) (f : R.Placid l c) (np : NS p) (nq : NS q) :
    ((R.land l p).d (R.land l q)).val =ₐ[2] hdist p q := by
  have m₁ := (R.accepts np).sails (u:=0) (ns_std _)
  have m₂ := (R.accepts nq).sails (u:=0) (ns_std _)
  have e := h.reached l m₁ m₂
  rw [HPanel.hdist_chamber] at e
  rw [land,land,← v.reached_zero l np,← v.reached_zero l nq]
  rtrop only [h.retained f m₁ m₂,e]

variable (l)

theorem driftless (v : R.Valid a) :
    ((office z l).P (R.C.inlaid l (R.pair 0))).d (R.land l 0) ≺ 1 := by
  have e := h.reached l sails_home ((R.accepts (p:=0) (ns_std _)).sails (u:=0) (ns_std _))
  rw [reached_home,v.reached_zero l (p:=0) (ns_std _),
    show (home z).h = (0 : Pano z).chamber 0 by standardize; rfl,hdist_self] at e
  unfold land
  rtrop only [e,(office z l).d (R.C.inlaid l (R.pair 0)) (R.fore l 0)]

theorem tilt (v : R.Valid a) (np : NS p) (nq : NS q) {θ} (u : NS θ) :
    ((inbound s (R.C.torch.returner (shearAmount s.a θ)) (R.land l p)).d
      (R.land l q)).val ≤ₐ[2] hdist (p.chamber θ) (q.chamber 0) := by
  let i := inbound s (R.C.torch.returner (shearAmount s.a θ))
  have k : (office z l).P (i (R.fore l p)) = i (R.land l p) :=
    Tube.map_P _ (R.C.torch.returner_couple l (small_shear l u)).symm _
  change ((i (R.land l p)).d ((office z l).P _)).val ≤ₐ[2] _
  rw [← k]; unfold i
  have d := h.reached l ((R.accepts np).sails u) ((R.accepts nq).sails (u:=0) (ns_std _))
  rw [v.reached_zero l nq] at d
  have e := (i (R.fore l p)).d_triangle (R.reached l (p.chamber θ) (R.tack p)) (R.fore l q)
  have b := (office z l).d (i (R.fore l p)) (R.fore l q)
  unfold i at *
  rtrop only [b,e,d,(v.ahead l np u).symm]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Cruise.Geometry
