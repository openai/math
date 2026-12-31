module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.RigLeg

/-!
# # Physical readout on cells
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory

namespace Ordnance

variable {R : Roster} {S : Shape R} {A : Ordnance S} {r : Reed S}
  {p : Scan A.D r} {c : A.Call} {X : A.Cell r.layer} {Y : A.Rig}

namespace Cell

/-- A landing on a cell. Both generic arc and residual point are recorded.
The scan provides the prescription for which branch. -/
structure Blink (X : A.Cell r.layer) (p : Scan A.D r) (c : A.Call) where
  x : X.M.space c.F.ring
  y : X.M.special.space R.home
  t : core.proj R.p _ (X.M.flexBase.app x) = (c.t : c.F.ring)
  data : r.layer.base.app (X.M.map.app x) = (S.forget le_top).app c.p.data
  red : X.M.space.map c.F.red x = X.M.spIncl.app y
  pick : r.dry (X.M.special.map.app y) = p.pick c.p.badge.inspector c.d

namespace Blink
variable (b : X.Blink p c)

lemma param : X.farm.param.val b.x = (c.t : c.F.ring) := b.t

def touch (h : c.Available) : X.farm.param.Touch where
  A := c.F.valEnv h.scale
  x := b.x
  hx := by erw [b.param]; exact h.1
  norm := by erw [b.param]; exact div_self h.scale.ne'

end Blink

open Classical in
def view (X : A.Cell r.layer) (p : Scan A.D r) (c : A.Call) :
    VDivR X.farm.param →ₗ[ℝ] ℝ :=
  if h : c.Available ∧ Nonempty (X.Blink p c)
    then (-Real.log ‖c.t‖) • (h.2.some.touch h.1).eval else 0

end Cell

namespace Turns
variable {a : X.Arrow Y.cell}

/-- A landing from any arrival on any booking through a rig. -/
def blink (ha : Turns p a) {z} (hy : Y.M.Arrived Y.r c.t c.p c.d z) :
    X.Blink p c where
  x := a.map.map.app z
  y := a.special.map.app hy.root.pt
  t := by
    change core.proj _ _ (r.layer.t.app (X.M.map.app _)) = _
    erw [← Space.comp_app a.map.map, a.map.over, Space.comp_app, a.layer.t, a.unit, Ground.ram_one]
    exact hy.param
  data := by
    rw [← Space.comp_app a.map.map, a.map.over, Space.comp_app, a.layer.base, hy.data]
    exact S.forget_forget ..
  red := by
    rw [← a.map.map.naturality, ← Space.comp_app, a.map.comm]
    rfl
  pick := by
    rw [← Space.comp_app, a.special.over]
    exact ha c.p.badge.inspector _

end Turns

lemma Body.blink [ScanAPI R] [PlateauAPI R] (b : A.Body) (v : r.Valid) (h : c.Available)
    (X : A.Cell r.layer) (p : Scan A.D r) : Nonempty (X.Blink p c) := by
  obtain ⟨Y,_,ha⟩ := b.activate p X v
  obtain ⟨_,hy⟩ := (Y.nice.toValid.arrives Y.r h.scale c.p c.d).exists
  exact ⟨ha.blink hy⟩

/-- Short-term until view with Plateau addition. -/
class BlinkLaw (R : Roster) : Prop where
  arc_unique {S : Shape R} {O} {T : Trait S} {M : Model O T} (hv : M.Valid)
    {F : FieldOver R.toGround} (t : unitBall F.K) (ht : 0 < -Real.log ‖t‖)
    (x y : M.space F.ring)
    (tx : core.proj R.p _ (O.t.app (M.map.app x)) = (t : F.ring))
    (ty : core.proj R.p _ (O.t.app (M.map.app y)) = (t : F.ring))
    (b : O.base.app (M.map.app x) = O.base.app (M.map.app y))
    (p : O.space.map F.red (M.map.app x) = O.space.map F.red (M.map.app y)) : x = y

namespace Cell.Blink

lemma residue (b : X.Blink p c) :
    r.layer.space.map c.F.red (X.M.map.app b.x) =
      r.layer.spIncl.app (X.M.special.map.app b.y) := by
  rw [← X.M.map.naturality, b.red]
  exact b.y.2

variable [BlinkLaw R]

lemma unique (h : c.Available) (b e : X.Blink p c) : b.x = e.x :=
  BlinkLaw.arc_unique X.nice.toValid c.t h.scale _ _ b.t e.t
    (b.data.trans e.data.symm) (by
      rw [b.residue, e.residue, r.dry_injective (b.pick.trans e.pick.symm)])

lemma view (b : X.Blink p c) (h : c.Available) :
    X.view p c = (-Real.log ‖c.t‖) • (b.touch h).eval := by
  rw [Cell.view, dite_eq_left (And.intro h ⟨b⟩)]
  let e := (show Nonempty _ from ⟨b⟩).some
  have : e.touch h = b.touch h := by
    unfold touch; congr 1
    exact unique h _ _
  rw [← this]


end Cell.Blink

variable [PlateauAPI R] [BlinkLaw R]

lemma Turns.view {a : X.Arrow Y.cell} (ha : Turns p a) (h : c.Available) (d) :
    c.run Y (a.transplant.fee d) = X.view p c d := by
  obtain ⟨z,hz⟩ := (Y.nice.toValid.arrives Y.r h.scale c.p c.d).exists
  rw [Call.run, Model.measure_spec h.scale (Y.nice.toValid.arrives _ h.scale _ _) hz,
    (ha.blink hz).view h, LinearMap.smul_apply, LinearMap.smul_apply]
  apply congrArg
  exact VDivR.eval_pull _ (hz.touch h.scale).hx a.farmMap.gdMap a.farmMap.away d

variable [ScanAPI R]

lemma Body.view_eq (b : A.Body) (v : r.Valid) (h : c.Available)
    {c' : A.Call} (h' : c'.Available) (g : c.run = c'.run) :
    X.view p c = X.view p c' := by
  obtain ⟨_,_,ha⟩ := b.activate p X v
  exact LinearMap.ext fun d => by rw [← ha.view h d, ← ha.view h' d, g]
end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
