module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Month.Warm
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Sales
public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Receipts
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Through
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Wheel.WheelCaps

/-!
# Peak Axis: fixed-refinement payment
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter PIT.Forge


namespace Arena

open LinearAlgebra.Langlands

variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {n : ℕ} {a : Arena.Appointment P}

variable {u : v.Pick} {m : Month P u} (d : Dawn v)

private lemma cloud (h : m.Valid) : (m.recipe v.sky).duo = P.cloud u :=
  congrArg (Duplex.mk v.clear) (funext fun b => funext fun c => h.cut v.sky b c)

private lemma safe (m : Month P u) {x b c} (g : v.m.Good)
    (pr : v.m.Q.Protected (qr (v.head.label x b)) c) :
    (m.bill v.sight).Safe c x b := by
  intro w hw
  change v.m.Q.Protected (v.ray (w,v.horizon b)) c
  obtain ⟨l,pos,rise⟩ := v.rise _ _ (v.horizon b) hw.1
  rw [rise, horizon_label]
  have up {z} (h : v.m.Q.Shelter c z) : v.m.Q.Shelter c (z + v.m.Q.hor l) := by
    obtain ⟨y,p,tr⟩ := h
    exact ⟨y + v.m.Q.hor l,
      by rw [map_add]; exact PointedCone.add_mem_algInterior p (g.healthy.hor_silver pos).2.2,
      by simpa using tr⟩
  exact ⟨up pr.1, by rw [add_right_comm]; exact up pr.2⟩

private lemma hot (h : m.Valid) (g : v.m.Good) (b : v.head.Valid v.F) :
    (m.bill v.sight).Hot d.w d.yaw := by
  refine ⟨h.fits g ((v.horizon_bright ..).mpr (d.live b)) le_rfl, ?_⟩
  change v.m.Q.H (v.ray (v.wide.here d.w, v.horizon d.yaw)) ∈ _
  rw [horizon_label]
  exact (g.healthy.pos.mp d.positive).2.2

variable {Y : Fin (n+1) → v.Years → Tokens} {E : Battery v.machine}
variable {f : ∀ j, StepOp (Y j) E}

private lemma rider (h : m.Valid) (b : v.head.Valid v.F)
    (g : v.m.Good) (l : v.m.HasLanes) (dim : m.O.dim ≤ n)
    {x : ∀ j, Button v.machine (Y j)}
    (play : Plays v.wide f x) (paid : ∀ j, m.Prize d (x j))
    {D : Type} [AddCommGroup D] (p : v.Plan D) (c : D) (eq : p.path c = v.horizon d.yaw) :
    (m.recipe p).Rider m.O.native ((m.recipe p).native d.w c) d.w c f := by
  have live : p.head.live d.w c := by
    rw [p.bright,eq,horizon_bright]
    exact d.live b
  obtain ⟨z,L⟩ := (h.recipe p l g).live live
  refine ⟨h.ready.sound, h.mix, Nat.lt_succ_of_le dim, L _ ?_, rfl, rfl,
    m.raises z, x, play, fun j => ?_⟩
  · exact ⟨le_rfl, fun _ => by simp⟩
  · change m.q.Voucher _ _ (p.path c).1
      (m.q.shape (_, (p.path c).1)) (m.fee (p.path c).2)
    rw [eq]
    exact paid j

variable [Bakery.Kit] [WageKit] (g : a.Ground n) (veh : a.Vehicle)
variable {s : Stock v} (earn : ∀ u, (a.month u).Earn s)
variable {W : v.Years → Tokens} (w : Reserve v.st W)
include g veh earn w

private lemma simmer (k t) (tp : 0 < t) (align : (count k t : ℚ) * mesh k = t) :
    P.Simmer d s n W k t := by
  intro u Y E f disj runs
  have b := veh.bond.basic.heading
  have m := g.month u
  have team := d.team w runs disj tp align
  obtain ⟨x,play,tw⟩ := d.buttons runs
  have r := rider _ m b g.mount g.lanes (g.dim u) play
    (fun j => m.award b d w (earn u) tp align (tw j))
    v.sky _ rfl
  rw [← cloud m]
  exact (m.backed g.mount g.lanes v.sky).walks team r

private lemma coarse [Bakery.Receipts] :
    P.Burns d s n W (fun _ => 1) 1 True := by
  intro u Y E f setup runs
  have b := veh.bond.basic.heading
  have m := g.month u
  have align : (count 1 1 : ℚ) * mesh 1 = 1 := by norm_num [count,mesh]
  have team := d.team w runs setup.disj one_pos align
  obtain ⟨x,play,tw⟩ := d.buttons runs
  let D := d.scale 1 one_pos
  have r := rider D m b g.mount g.lanes (g.dim u) play
    (fun j => m.award b d w (earn u) one_pos align (tw j))
    v.sight D.yaw rfl
  refine ⟨walks f m ((m.backed g.mount g.lanes v.sight).walks team r), ?_⟩
  intro _ c x e _ pr cov
  have cap := Wheel.capped g.aboard g.extra m
  have late := (m.charged g.mount g.lanes v.sight).late cap team setup.usage.spare.roleSpare r
    (hot D m g.mount b) c x e (safe _ g.mount pr) cov
  rw [← m.duo]
  intro A mk ft op fits
  exact late A mk ⟨widen_near ft.width,ft.allowed,ft.badge,ft.trim⟩ op.spare (widen_fits fits)

end Arena

theorem heat [Bakery.Kit] [Bakery.Receipts] [WageKit] : HeatLaw where
  heat d _ g e veh _ w := ⟨Arena.coarse d g veh e w, Arena.simmer d g veh e w⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
