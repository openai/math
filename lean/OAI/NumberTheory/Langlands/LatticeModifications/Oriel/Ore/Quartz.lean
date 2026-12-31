module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Ore.Streak
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Invitation
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Xray
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Gilt
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Postmark
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Horizontal price polynomial on a plaque

Read a yawed seed on a paid rank-one assay.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open DG Lab _root_.Filter Supply PIT Emission XP
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false

namespace Ore
variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {b : x.Buttons} {s : ℕ → ℕ}
  (hb : t.Backed U F a m b s)

open _root_.CategoryTheory

variable (t U F a m)

def stone (z : Seal.Mode) (w : (x.scene U F m).seed.Obj) (y : ℚ) :=
  (t.venue U F a m z).P.χ (((t.scene U F a m).gen z).obj (atYaw t U F a m w y))

variable {t U F a m}

variable [CastLaw] [CanvasLaw] [Service]
  [MonocleAPI] [OpenWater] [HarborCore]

include hb

lemma quartz (z : Seal.Mode)
    {w : (x.scene U F m).seed.Obj} (hw : Ordinary w)
    {p : (bare x U F m).test.Packet}
    (one : (bare x U F m).test.rank p = 1)
    {y : ℚ} (l : BareLive p a w y)
    {value} (rate : (t.duo F a m).Quote (m.station U F) (port U F m w p).tag.width y value) :
    MvPolynomial.eval (rc (qr ((t.bill U F a m).test.label (xray t a p))))
        (stone t U F a m z w y) = (value : ℂ) := by
  have setup := hb.life.polished
  have valid := setup.toProduction.valid

  have paid := xray_bino setup.toStocked l
  obtain ⟨v⟩ := MonocleAPI.get hb
  let Y := (t.bill U F a m).studio.heart.mint
  have yes : Y.Good 1 := (Heart.master _).toGood
  obtain ⟨S⟩ := valid.sightline z yes
  have r : (t.bill U F a m).test.rank (xray t a p) = 1 := one
  refine (postmark valid yes r (Studio.Sightline.iso S _ _ paid.paid.live)).trans ?_
  apply congrArg Complex.ofReal
  refine (v.scales.len_eq _).symm.trans (((len _).rk_monic (v.monic paid.paid)).symm.trans ?_)
  have h := paid.paid.swarm
  rw [Length.rk, v.range paid.paid paid.yaw (forms hb h)]
  have mass := gild setup.toSetup (w := atYaw t U F a m w y) r hw
  exact (grade hb h rate (forms hb h) mass).trans (one_mul _)

end Ore
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
