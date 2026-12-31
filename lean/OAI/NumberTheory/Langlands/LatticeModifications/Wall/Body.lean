module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cell
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallArm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Spotlight

/-!
# Geometry of cells, API

Here 'body' includes the supply at each layer, the ability to pull
cells to new (still unactivated) layers, and fee splitting.
We include a further supply for a model that is not necessarily normal.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

open AG Filter _root_.CategoryTheory

variable {R : Roster} {S : Shape R}
  {A : Ordnance S} {O P Q : Layer S}

def Cell.Arrow.stamp {X : A.Cell O} {Y : A.Cell P} (a : X.Arrow Y) :
    VDiv X.farm.param →+ VDiv Y.farm.param :=
  VDiv.pull a.farmMap.gdMap a.farmMap.away

/-- A layer is usable. -/
structure Holds (A : Ordnance S) (O : Layer S) : Prop where
  valid : O.Valid
  high : A.floor ≤ O.level

lemma Cell.holds (X : A.Cell O) : A.Holds O := ⟨X.nice.layer,X.high⟩


structure Body (A : Ordnance S) : Prop where
  high : 1 ≤ A.floor
  root (O : Layer S) : O.Valid →
    (A.trivial O).Nice ∧ (A.trivial O).Loose A.N
  policy {O : _} : A.Holds O → (A.cellar O).Policy
  width {O : _} (X : A.Cell O) {w} : S.ValidWidth w →
    X.farm.hrz w ∈ X.farm.special.gd.weak
  access {O : _} (X : A.Cell O) : ∃ d, VDivR.Eff d ∧
    ∀ ⦃w⦄, S.ValidWidth w → ∃ ε : ℝ, 0 < ε ∧
      X.farm.hrz w - ε • X.farm.cl d ∈ X.farm.special.gd.positive
  shift {O P : Layer S} (f : P.Map O) (X : A.Cell O) : f.e = 1 → P.Valid →
    ∃ (Y : A.Cell P) (a : X.Arrow Y), a.layer = f ∧
      ∀ ⦃w⦄, w ∈ X.farm.special.gd.positive →
        EPicR.pull a.transplant.map w ∈ Y.farm.special.gd.positive
  uniq {O P : Layer S} {X : A.Cell O} {Y : A.Cell P} {a b : X.Arrow Y} :
    a.layer = b.layer → a = b
  split {O : _} (X : A.Cell O) {d e : VDiv X.farm.param} :
    d.Effective → e.Effective →
      ∃ (Y : A.Cell O) (a : X.Arrow Y), a.layer = .refl _ ∧
        ∃ c l r : VDiv Y.farm.param, c.Effective ∧ l.Effective ∧ r.Effective ∧
          a.stamp d = c+l ∧ a.stamp e = c+r ∧
          Disjoint (Y.farm.supp (RealCoeff.of l)) (Y.farm.supp (RealCoeff.of r))
  tiny {O : _} (X : A.Cell O) (J) : X.farm.Level J →
    ∃ (Y : A.Cell O) (a : X.Arrow Y), a.layer = .refl _ ∧
      ∃ d : VDiv Y.farm.param, d.Effective ∧
        a.transplant.Claims J (RealCoeff.of d) ∧ a.transplant.Virtue (RealCoeff.of d)

  rise {O P : Layer S} (f : P.Map O) (M : Model O A.T) :
    f.e = 1 → A.Holds P → M.Polarized → M.Loose A.N →
      ∃ (Y : A.Cell P) (a : Y.M.Map M),
        a.layer = f ∧ Y.M.act.Equivariant M.act a.map
  uniq_rise {O P : Layer S} (M : Model O A.T) {Y : A.Cell P} {a b : Y.M.Map M} :
    M.Polarized → a.layer = b.layer → a = b
  rig_transfer {X Y : A.Rig} (a : X.Arrow Y) :
    a.transplant.Transfer A.depth A.depth

namespace Body

variable (h : A.Body)
include h

lemma pos (X : A.Cell O) : (1 : ℕ∞) ≤ O.level := by
  exact_mod_cast h.high.trans X.high

def basic (hO : A.Holds O) : A.Cell O :=
  ⟨A.trivial O,(h.root _ hO.valid).1,(h.root _ hO.valid).2,hO.high⟩

lemma day (X : A.Cell O) : X.farm.Day S.dim :=
  (h.policy X.holds).day X

lemma upper (X Y : A.Cell O) : ∃ Z, X ≤ Z ∧ Y ≤ Z := by
  obtain ⟨Z,hx,hy⟩ := (h.policy X.holds).upper X Y
  exact ⟨Z,cellar_below.mp hx,cellar_below.mp hy⟩

variable {X : A.Cell O} {Y : A.Cell P}
lemma ok (a : X.Arrow Y) : a.transplant.OK :=
  a.farmMap.ok (h.day Y).good.toRegular (h.day X).good.toRegular

lemma pull_hrz (a : X.Arrow Y) (w) :
    EPicR.pull a.transplant.map (X.farm.hrz w) = Y.farm.hrz w :=
  a.farmMap.pull_hrz (h.pos X) w

end Body

/-- An activation over an inflated cell. -/
def Turns {r : Reed S} (p : Scan A.D r)
    {X : A.Cell r.layer} {Y : A.Rig} (a : X.Arrow Y.cell) : Prop :=
  (a.layer.reed.trans (.down r)).Reads Y.r.scan p

namespace Body

variable [ScanAPI R] (h : A.Body) {r : Reed S}
include h

lemma activate (p : Scan A.D r) (X : A.Cell r.layer) (hr : r.Valid) :
    ∃ Y : A.Rig, ∃ a : X.Arrow Y.cell, Turns p a := by
  obtain ⟨U,hU,f,hf⟩ := ScanAPI.realize p hr
  obtain ⟨Z,a,ha,-⟩ := h.shift (f.total 1) X rfl hU
  refine ⟨Z.rig U.reading,a,?_⟩
  intro B _ i d
  change (a.layer.sp ≫ r.openDry).app _ = _
  rw [ha,f.sp]
  exact hf i d

lemma activate_uniq {p : Scan A.D r} {X : A.Cell r.layer} {Y : A.Rig}
    (hr : r.Valid) {a b : X.Arrow Y.cell} (ha : Turns p a) (hb : Turns p b) : a = b := by
  refine h.uniq (Layer.Map.ext_of_sp X.holds.valid (a.unit.trans b.unit.symm) ?_)
  have eq : a.layer.reed.trans (.down r) = b.layer.reed.trans (.down r) :=
    ScanAPI.unique (X:=Y.screen) Y.cell.holds.valid hr ha hb
  have eq' : a.layer.sp ≫ r.openDry = b.layer.sp ≫ r.openDry :=
    congrArg Reed.Map.f eq
  rw [CategoryTheory.cancel_mono] at eq'

  unfold Layer.Map.reed
  congr

end Body
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open Filter
class BodyAPI (R : Roster) : Prop where
  body (S : Shape R) : ∀ᶠ A in S.ordHigh, A.Body
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
