module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GearLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.ReloadAPI
public import OAI.NumberTheory.Langlands.BUP.Map

/-! Enhanced acceleration on the nose -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open Emission Supply PIT
open Recast
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law] [BUP.Law] [U.CI]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}
variable {g : Focus O} {e : Spool f U} {a : O.Scope}
variable (d : O.Acc) (k : Mount e g) (r : Lens g) (u : a.Open)

namespace Iceblink

def Cured (x : Reel (k.setup r u).player O.future)
    (accelerates : Gear O.venue.C O.future.cat) (shape : accelerates.ac = x.acc)
    (post : Postage (f.money U) (f.vault U) e.cast.loc)
    (i : a.Eye) : Prop :=
  ∃ (Q : Gear O.future.cat (f.vault U).metal.C)
    (t : PrismGel post (g.gaze i.p) accelerates Q),
    -- Enhanced row viewer
    O.future.Via (f.bankvault U) id (fun _ => (g.gaze i.p).code) Q.code ∧
    let charge := Q.ac.seq (f.vault U).H0
    -- Can read by Gather (on zeroth cohomology)
    Receives O.future (fun _ => g.Γ i.p) charge ∧
    -- Reading our enhanced comparison yields an upright Flash, under **any** gather
    ∀ y : O.future.Gather (plan U (f.E U)) (fun _ => g.Γ i.p),
      ∀ sy : y.get = charge,
        (⟨y, sy.symm ▸ (shape ▸ t.flash)⟩ : Flash x e.cast ((k.setup r u).eye i)).Upright


end Iceblink

structure Iceblink extends Reload d k r u where
  accelerates : Gear O.venue.C O.future.cat
  code : accelerates.code = d
  shape : accelerates.ac = reel.acc
  post : Postage (f.money U) (f.vault U) e.cast.loc
  cured : ∀ i, Iceblink.Cured k r u reel accelerates shape post i

class IceblinkLaw : Prop where
  form {I : Type} [Serre.Available.{0}] [Db.Law] [BUP.Law] {f : Starlight}
    {U : UFrame I} [U.CI] {A : f.S.Request} {p s F G} {i : (f.S.theme I).Pad U}
    {c : Seal.Mode} :
    f.Bright →
    Loop.Ringing U f.y p s A F G →
    Loop.Fits A F G i →
    ∀ (b : StarFinder f U F i.data c) {e : Spool f U} (k : Mount e b.focus)
      (r : Lens b.focus) {a : (f.bare U F i.data c).Scope} (u : a.Open),
      Nonempty (Iceblink (f.accel c A F G i) k r u)


end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
