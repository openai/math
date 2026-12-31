module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cap
public import OAI.NumberTheory.Langlands.AG.GD.WhiskerLine
public import OAI.NumberTheory.Langlands.AG.GD.Tile

/-!
# Peak action at level one
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space GD _root_.CategoryTheory

namespace Fan
variable {R : Roster} {S : Shape R}

/-- Raw action and distinguished line, over any groupoid mapping to the
level-one action. -/
structure Glider (f : Fan S) where
  rudder : (S.gd 1).Action (prod.fst (Y := f.land))
  string : ELine rudder.gd

namespace Glider
variable {f : Fan S} (K : Glider f)
variable {Y : Space R.k} {H : GD Y} {u : Y ⟶ S.atlas 1}
  (U : H.Map (S.gd 1) u)

def height : K.rudder.gd.lineR :=
  f.unitSlope • EPicR.cls K.string

abbrev sky : H.Action (prod.fst (Y := f.land)) :=
  K.rudder.whisker U

def tip : (K.sky U).gd.lineR :=
  K.rudder.lineWhisker U K.height

structure Valid : Prop where
  tile {Y : Space R.k} {H : GD Y} {u : Y ⟶ S.atlas 1}
      (U : H.Map (S.gd 1) u) (t : H.Tiled) (b : H.TileBase) :
    (K.sky U).gd.Tiled ∧ (K.sky U).gd.TileBase
  launch {A : Ordnance S} (X : A.PeakBody f) (d : X.Dorsal) :
    ∃ V : X.G.Map K.rudder.gd (prod.lift (X.farm.special.low X.level)
        (X.farm.spIncl ≫ X.P.dir)),
      V.arr ≫ K.rudder.map.arr = X.one.arr ∧ linePull V K.height = X.P.xi


variable {K U} {Z : Space R.k} {I : GD Z} {v : Z ⟶ Y}
variable {A : Ordnance S}

lemma pull_tip (K : Glider f) {q : Z ⟶ S.atlas 1} {P : I.Map (S.gd 1) q}
    (V : I.Map H v) (e : V.arr ≫ U.arr = P.arr) :
    linePull (K.rudder.equivariant_whisker_whisker V e).map (K.tip U) = K.tip P :=
  K.rudder.lineWhisker_whisker _ _ _ e K.height

variable (U)

lemma Valid.lift (h : K.Valid) (X : A.PeakBody f) (d : X.Dorsal)
    {p : Z ⟶ X.farm.special.space} (P : I.Map X.G p)
    (V : I.Map H v) (e : V.arr ≫ U.arr = P.arr ≫ X.one.arr) :
    ∃ W : I.Map (K.sky U).gd (prod.lift v (p ≫ X.farm.spIncl ≫ X.P.dir)),
      W.arr ≫ (K.sky U).map.arr = V.arr ∧
      linePull W (K.tip U) = linePull P X.P.xi := by
  obtain ⟨L, le, lp⟩ := h.launch X d
  obtain ⟨W, we, wp⟩ := K.rudder.exists_map_whisker U (P.trans L) V (by
    rw [e, ← le]; rfl)
  exact ⟨W, we, (wp K.height).trans ((linePull_trans ..).trans (congrArg _ lp))⟩

lemma Valid.lift_self (h : K.Valid) (X : A.PeakBody f) (d : X.Dorsal)
    {p : X.farm.special.space ⟶ Y} (P : X.G.Map H p) (e : P.arr ≫ U.arr = X.one.arr) :
    ∃ W : X.G.Map (K.sky U).gd (prod.lift p (X.farm.spIncl ≫ X.P.dir)),
      W.arr ≫ (K.sky U).map.arr = P.arr ∧ linePull W (K.tip U) = X.P.xi := by
  obtain ⟨W, we, wp⟩ := h.lift U X d (refl _) P e
  exact ⟨W, we, wp.trans (linePull_refl _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fan.Glider
