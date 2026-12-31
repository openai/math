module

public import OAI.NumberTheory.Langlands.Cells
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.Port.PortStrip

/-!
# Turning the hub via bundles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith

section

variable {R : Arith} [LMS.CompletionTheory.{0}] {A B : Row R.B} (v : R.Place)

theorem _root_.OAI.NumberTheory.Langlands.Port.sim_sys (p : Port A.obj B.obj) : BT.Similarity (p.sys (A := A) (B := B) v) 1 :=
  .of_sup zero_le_one (p.sys_shift v) (p.sys_sup v) (by simp)

theorem _root_.OAI.NumberTheory.Langlands.Port.sys_strip (p : Port A.obj B.obj)
    (s : Specialization v) [s.Good] (a b : ℝ) (x : A.bdl.Cut) :
    p.sys v (Place.Lat.pt (A := A) (s.strip a b _ x)) =
      Place.Lat.pt (A := B) (s.strip a b _ (p.cut x)) := by
  rw [p.sys_pt]
  exact congrArg (Place.Lat.pt (A := B)) (p.lat_strip s _ _ _)

end

variable {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]
variable [LMS.CompletionTheory.{0}] {v : M.S.Place} (s : Specialization v)

abbrev Auto := IsoA M.hub.inB M.hub.inB

variable (v) in
def turn (u : M.Auto) : v.system M.hubRow → v.system M.hubRow :=
  (Port.ofIso u).sys v

variable {M}

theorem turn_act (u : M.Auto) (x : v.system M.hubRow) :
    M.turn v u x = v.system.act ⟨u,rfl⟩ x :=
  Port.sys_ofIso v (⟨u,rfl⟩ : M.hubRow.Iso M.hubRow) x

theorem similarity_turn (u : M.Auto) : BT.Similarity (M.turn v u) 1 :=
  Port.sim_sys _ _

@[simp] theorem turn_zero (u : M.Auto) : M.turn v u 0 = 0 :=
  Port.sys_zero _ _

@[simp] theorem turn_refl (x : v.system M.hubRow) : M.turn v (.refl _) x = x :=
  (turn_act ..).trans (v.system.act_refl x)

theorem turn_trans (u w : M.Auto) (x : v.system M.hubRow) :
    M.turn v (u.trans w) x = M.turn v w (M.turn v u x) := by
  simp only [turn_act]
  exact v.system.act_trans (⟨u,rfl⟩ : M.hubRow.Iso M.hubRow) (⟨w,rfl⟩ : M.hubRow.Iso M.hubRow) _

theorem turn_placedPt {a : Word} (e : a.Placement) (u : M.Auto) (x) :
    M.turn v u (M.placedPt e x) =
      ((M.land e).trans (.ofIso u)).sys v x :=
  (Port.sys_trans ..).symm

theorem turn_sunPt [s.Good] (u : M.Auto) {p p'}
    (h : (Port.ofIso u).cut (M.repCut p) = M.repCut p') (t) :
    M.turn v u (M.sunPt s p t) = M.sunPt s p' t := by
  unfold turn sunPt
  rw [← h]
  exact Port.sys_strip (A := M.hubRow) (B := M.hubRow) ..

variable {s} {z w : Set Wire}

/-- The automorphism sends a given cell to another. -/
def Carries (s : Specialization v) (z w : Set Wire) (u : M.Auto) : Prop :=
  ∀ ⦃x⦄, M.Reach s z x → M.Reach s w (M.turn v u x)

namespace Carries
variable {u : M.Auto}

def map (h : Carries s z w u) (x : M.Cell s z) : M.Cell s w := ⟨_,h x.reached⟩

@[simp] theorem pt_map (h : Carries s z w u) (x : M.Cell s z) :
    (h.map x).pt = M.turn v u x.pt := rfl

theorem similarity (h : Carries s z w u) : BT.Similarity h.map 1 :=
  Cell.similarity_pt.cancel_one ((similarity_turn u).comp_one Cell.similarity_pt)

theorem mk (sun : ∀ {p : M.space.pred Mat.one}, Lives z p →
      ∀ t, M.Reach s w (M.turn v u (M.sunPt s p t)))
    (placed : ∀ {a : Word} (e : a.Placement), e.range ⊆ z →
      ∀ x, M.Reach s w (M.turn v u (M.placedPt e x))) :
    Carries s z w u := by
  intro x hx
  refine Cell.maps_reach ((similarity_turn u).comp_one Cell.similarity_pt)
    (by simp; exact .zero) (fun hp t => sun hp t) placed ⟨_,hx⟩

end Carries

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
