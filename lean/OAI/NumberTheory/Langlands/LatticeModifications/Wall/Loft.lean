module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Needle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Vista
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Climate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
public import OAI.NumberTheory.Langlands.AG.API

/-!
# Climate control for needles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

class LoftAPI (S : Shape R) : Prop where
  climate {O : Layer S} {hl f T N} {P : Needle O hl T f} :
    P.Sound N → P.farm.Climate
  pure {O : Layer S} {hl f T N} {P : Needle O hl T f} :
    P.Sound N → PureDim P.space (O.raw + S.dim + 1)

alias Needle.Sound.climate := LoftAPI.climate
alias Needle.Sound.pure := LoftAPI.pure

variable {O : Layer S}

lemma Silo.cart {C : Air S O.level} (M : Silo O C) :
    IsPullback M.farm.spIncl M.farm.special.map M.map O.spIncl := by
  refine Space.isPullback_of_app rfl (fun _ _ _ h _ => Subtype.ext h) ?_
  intro A x y e
  have h : M.t.app x = (0 : R.Coord A) := (congrArg O.t.app e).trans y.2
  exact ⟨⟨x, h⟩, rfl, Subtype.ext e⟩

namespace Needle.Sound

open Crewed Space

variable {hl : 0 < (O.level:ℕ∞)} {f : Fan S} {T : Trait S} {N : Precision S}
variable {P : Needle O hl T f}

lemma pure_sp [LoftAPI S] [ClimateAPI S] (h : P.Sound N) :
    PureDim P.farm.special.space (O.raw + S.dim) :=
  h.climate.pure_sp h.pure

variable [VistaAPI S] [ChartedAPI R.k]

lemma proper_map (h : P.Sound N) :
    PQPProper P.sil.map :=
  h.proper.comp ((VistaAPI.vista f).proper.base (prod.isPullback ..).flip)

lemma proper_special (h : P.Sound N) :
    PQPProper P.farm.special.map :=
  h.proper_map.base P.sil.cart

end Needle.Sound
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
