module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Launchpad
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Relief
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Breeze

/-! # Bending along segments -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict

open _root_.CategoryTheory Chord

variable {J D ι : Type} [AddCommGroup D] {M : Machine J} {e : Edict M D ι}

namespace Leans
variable (l : e.Leans) (x y : D) (h : e.head.eff (y - x))

def veer : l.wind (-x) ⟶ l.wind (-y) :=
  Functor.whiskerLeft (l.wind (-x)) (l.fly h) ≫
    eqToHom (by rw [← l.wind_add, neg_sub, ← add_sub_assoc, neg_add_cancel, zero_sub])

theorem track_veer (p) : Track ((l.veer x y h).app p) := by
  unfold veer
  rw [NatTrans.comp_app, eqToHom_app]
  exact (Track.fly l h _).comp (.cast _)

theorem fly_iso {z : D} (a : e.head.eff z) (w : z = 0) : IsIso (l.fly a) := by
  subst z
  exact l.fly_zero a

end Leans

structure Gust (e : Edict M D ι) where
  charge : I → D
  reaches (t) : e.head.eff (charge t)
  zero : charge 0 = 0
  effective (s : Seg) : e.head.eff (charge s.r - charge s.l)

namespace Gust

variable (g : Gust e) (h : e.Bends)

def pulse : e.program.test.Pulse where
  push t := h.push (g.reaches t)
  seg s := h.toLeans.veer _ _ (g.effective s)
  half s := by
    ext p
    exact ((h.toLeans.track_veer _ _ (g.effective s.L) p).comp
      (h.toLeans.track_veer _ _ (g.effective s.R) p)).uniq
      (h.toLeans.track_veer _ _ (g.effective s) p)
  unit := h.toLeans.fly_iso (g.reaches _) g.zero
  span := by
    ext p
    exact ((Track.fly h.toLeans (g.reaches all.l) p).comp
      (h.toLeans.track_veer _ _ (g.effective all) p)).uniq
      (Track.fly h.toLeans (g.reaches all.r) p)

theorem relief (t) : (g.pulse h).push t = e.relief (g.charge t) :=
  (h.relief (g.reaches t)).symm

end Gust
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict
