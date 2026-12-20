/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Perch
public import OAI.NumberTheory.RankCircuits.Assembly.Thin

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open Param

omit [PlaceAPI] in
theorem Param.charge_panel (z : Archive) (p : Param) :
    (p.panel (Dot z.E)).charge + L z.rankR p = J z.rankR p := by
  rw [J_eq]
  change (Panel.diag _ _ (fun _ => _)).charge + _ = _
  simp only [Panel.charge_const,Dot,Fintype.card_fin]
  rfl

namespace Cab

variable (F : Cab z)

def sky (s : Slot) (p : Param) := (F.orbit s (std p)).unitPt

def halo (s : Slot) (u : ℝ) (p : Param) := (F.frame s u p).unitPt

variable {s : Slot}

theorem halo_zero (h : z.main.Live s) : F.halo s 0 = F.sky s := by
  funext p; rw [halo,F.frame_zero h,sky]

theorem halo_own (h : z.main.Live s) (p) :
    F.halo s p.θ p = F.owned s (aim s p.θ) p := by rw [halo,F.frame_self h,owned]

theorem halo_move (u) (p) :
    F.halo s u p = view (F.rod s (aim s u)) (F.sky s (p.shear (-u))) :=
  (view_unitPt ..).symm

theorem halo_short (g : Short z.rankR (F.sky s)) (u) : Short z.rankR (F.halo s u) := by
  intro p q
  rw [halo_move,halo_move,Arena.Obj.Iso.d, ← ρ_shear _ p q (-u)]
  exact g _ _


variable {F}

theorem halo_tails (g : ∀ p q, (F.sky s p).UI (F.sky s q)) (u p q) :
    (F.halo s u p).UI (F.halo s u q) := by
  rw [halo_move,halo_move]
  constructor <;> intro a pos big <;> rw [Arena.Obj.Iso.tail] <;>
    exact (g ..).pos pos big

variable [SQ.Passage] [SQ.PassagePlus]

theorem rig
    (coup : F.Coupons) (gg : F.Gauges) (l : F.Lease) (h : Needle s)
    (short : Short z.rankR (F.sky s))
    (ui : ∀ p q, (F.sky s p).UI (F.sky s q)) :
    Rig z.rankR (F.halo s) (voucher z s (z.main.X s).volumeUnit testCap) := by
  have live : z.main.Live s := by trop only [h.good]
  have k := CalSlot.needle (z:=z) h
  have c := coup.needle h (k.rent F l)
  have gentle := h.gentle (z:=z)
  refine Thin.rig (a:=z.torque.body s 0) (b:=testCap)
    ⟨⟨gentle.quiet, by trop only,by trop only,by trop only,k.floor (by trop only) (by trop only)⟩,
      z.rankR_pos,F.halo_short short,halo_tails ui,?_,?_,?_⟩
  · intro p hp t ht
    have e : (step z.rankR p t).θ = p.θ := rfl
    rw [← e,F.halo_own live,e]
    exact c.ray p hp _ (phase_aim h _) t ht
  · intro p
    have e := c.recover p _ (phase_aim h _)
    rw [one_mul, Param.charge_panel] at e

    rw [F.halo_own live]
    exact e.refine (test:=fun X => X.box (testCap/2)) (fun _ b => Flag.box.mono b (by trop only))
  · rw [F.halo_zero live]
    exact gg.needle h

theorem shelter (gg : F.Gauges) (h : Limp s)
    (sh : Sheet z.rankR (F.sky s)) :
    Shelter (z.torque.body s 0) z.rankR (F.sky s) := by
  have g := h.gentle (z:=z)
  have live : z.main.Live s := by trop only [g.good]
  refine ⟨z.rankR_pos,g.quiet,sh,?_,?_⟩
  · intro p hp
    have e : (p.panel (Dot z.E)).charge = J z.rankR p := by
      rw [← Param.charge_panel,L,hp]; ring
    have t := F.ticket_ret p
    rw [e] at t
    rw [sky,F.orbit_zero live (by standardize; exact hp)]
    exact g.safe t
  · obtain ⟨c,k⟩ := gg.limp h
    refine ⟨c,fun p r hr => ?_⟩
    rw [sky,F.orbit_zero live (by standardize; rfl),
      show std { p with θ := 0 } = HParam.shear (std p) (std (-p.θ)) by standardize; simp [Param.shear],
      F.lamp_shear]
    exact k p r hr
