module

public import OAI.NumberTheory.Transcendence.Geo.Proj.LinePull
public import OAI.NumberTheory.Transcendence.Geo.ModSh.BC

/-!
# Line bundle pullback is base change of modules
-/

public section

namespace OAI.NumberTheory.Transcendence

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)}
variable {f : C(X, Y)} (φ : RingSh.Map (TopSite.map f) S R)

theorem RingSh.Map.isBC_mapLine (L : LineBundle S) :
    (φ.mapLine L).IsBC := φ.isBC_toMod

theorem ModSh.Map.IsBC.twist {φ : RingSh.Map (TopSite.map f) S R} {M : ModSh R} {N : ModSh S}
    {u : Map φ N M} (h : u.IsBC) (L : LineBundle S) :
    (u.twist L).IsBC := h

namespace RingSh.Map

variable {L : LineBundle S} {L' : LineBundle R}

@[expose] def mapLineOfEq (h : φ.lineMap L = L') :
    ModSh.Map φ L.toMod L'.toMod where
  stalk := (φ.mapLine L).stalk
  good := by subst h; exact (φ.mapLine L).good

@[simp] theorem mapLineOfEq_stalk_apply (h : φ.lineMap L = L') (x : X) (a : S (f x)) :
    φ.mapLineOfEq h x a = φ x a := rfl

theorem isBC_mapLineOfEq (h : φ.lineMap L = L') :
    (φ.mapLineOfEq h).IsBC := φ.isBC_toMod

end RingSh.Map

end OAI.NumberTheory.Transcendence
