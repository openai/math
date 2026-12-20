/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.Crystal.Convoy
public import OAI.NumberTheory.RankCircuits.VF.Forge.Cool

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


@[trop_unfold] abbrev bit := (Q 38000000)⁻¹

variable (z : Archive)

/-- Spectator matrix. -/
abbrev Band := z.k.mat z.Spect z.Spect

abbrev rate (P : Band z) := NF.price P / z.main.n
abbrev cost (P : Band z) := NF.ht P / z.main.n

/-- Strand in main vertical. -/
abbrev stem (P : Band z) : z.main.mat := z.k.strand _ P

theorem stem_clone : NF.Clones (stem z) := z.k.clones_strand ..

/-- Cheap integral automorphism. -/
structure Spin where
  P : Band z
  ok : NF.OK P
  paid : cost z P ≤ bit
  unit : ∃ B : Band z, NF.OK B ∧ B * P = 1

namespace Spin
variable {z} (a : Spin z)

abbrev A := stem z a.P

theorem price : z.main.price a.A ≤ bit :=
  (z.main.price_le ((stem_clone z).ok a.ok)).trans
    ((div_le_div_of_nonneg_right ((stem_clone z).ht a.P) (by xtrop)).trans a.paid)

theorem tiny : gust.Tiny (z.main.price a.A) := by xtrop only [a.price]
theorem cheap : z.main.Cheap a.A := by xtrop only [a.price]

theorem unitAt (p) : z.k.UnitAt p a.A := by
  obtain ⟨B,h,e⟩ := a.unit
  have b : z.main.OK (stem z B) := (stem_clone z).ok h
  have c : z.main.OK a.A := (stem_clone z).ok a.ok
  have v : stem z B * a.A = 1 := by
    rw [A, ← (stem_clone z).mul,e,(stem_clone z).one]
  exact NF.UnitAt.linv v (c.integralAt p) (b.integralAt p)

theorem ready : z.main.ReadyPilot (z.main.vert a.A) := by
  constructor
  · rw [z.main.priceB_vert]; xtrop only [a.price]
  · intro σ; rw [z.main.vert_apply]; exact (a.unitAt z.main.q).1

variable {s : Slot} {p : HPrime}

def onSlot (s) : (z.main.X s).Aut := z.main.pilot s (z.main.vert a.A)

theorem hom (hs : z.main.Live s) : (a.onSlot s).hom = z.main.ver s a.A :=
  z.main.pilot_hom hs a.ready

theorem rad (hs : z.main.Live s) (t) :
    (z.main.rad s t).comp (a.onSlot s).hom = (a.onSlot s).hom.comp (z.main.rad s t) := by
  rw [a.hom hs]; exact z.main.rad_ver hs a.cheap t

variable [PlaceAPI]

theorem tether (hs : z.main.Live s) (hp : z.main.Has p) (r : ¬ z.k.Ram p) :
    z.main.Tether s p (a.onSlot s) (Cab.vert a.A) :=
  z.main.tether_vert hs hp r a.ready (a.unitAt p)

def onPool (s) : (z.main.pool s hiSlot).Aut :=
  z.main.convoy s hiSlot (Cab.vert a.A)

private theorem ram (z : Archive) (l : Low s) (p) (hp : p ∈ z.main.hits s hiSlot) : ¬ z.k.Ram p :=
  fun r => by xtrop only [z.vf.ram p r, z.pool_hits_num l hp]

theorem rise_move (l : Low s) (Y : Snow z s) :
    (rise z s).map ((a.onSlot s).move Y) = (a.onPool s).move ((rise z s).map Y) :=
  z.main.poolLow_tether (ram z l)
    (fun p hp => a.tether (by xtrop) (z.main.hits_has hp) (ram z l p hp)) Y

theorem fall_move (l : Low s) (X : Wind z) :
    (fall z s).map ((a.onSlot hiSlot).move X) = (a.onPool s).move ((fall z s).map X) := by
  have h := z.main.poolHigh_tether (ram z l)
    (fun p hp => a.tether (by xtrop) (z.main.hits_has hp) (ram z l p hp)) X
  have e : (Cab.vert a.A).hiToLo = Cab.vert a.A := by standardize; rfl
  rw [e] at h
  exact h

end Spin

end OAI.NumberTheory.RankCircuits.VF.Forge
