module
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Well.Flash
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.PointLights

/-!
# Year wax pledge at a unary sticker
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Well

open Stereo Filter KH

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {K : Ac.{0}} [Tensor K]
  {E : Costumer K} {s : Script} {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {I : Type} {U : UFrame I}
  {o : Outpost B} {l : S.Scope o.p} {P : Lander.Plate l E s} {tag : KH.Tag o P}
  {a : S.QuakeShape} {D : Daylight S} {g : Dial l a} {x : Well l a U s}

lemma FlashAt.wax {r : l.RootDay a} {j : ℕ} {k} (h : x.FlashAt D g r j k) (supply : PointLights D o P tag)
    {f : Fleck (fun n => (x.T n).venue) j} (hf : f.FirstLight U r)
    (hw : f.blot.w = g.w) {b} (hb : b ∈ Set.Ioo (0 : ℝ) g.j) :
    WaxYears x.d x.T f b
      (fun i => Terrain.signet o (x.T i) f.blot (f.center i) b (k.word x.m.tray i)) := by
  obtain ⟨δ, hδ, near⟩ := hf.near
  filter_upwards [h, x.d.epoch.eventually_iff.mp near] with i hi near
  obtain ⟨A,ha,_,onA,⟨t,cl,fit⟩,day⟩ := hi
  have d := day t cl fit f ⟨hf.reads, δ, hδ, near⟩ hw
  have : (x.d.epoch.inn i).CI := ⟨_, d.flight.serial d.nonempty⟩
  obtain ⟨_,settled⟩ := supply.settles (fit.mono onA.face) d
  have owed := settled.redeemable hb
  have pass := (Terrain.pass_wax owed _).mpr
    (Terrain.signet_redeems owed d.nonempty d.flight)
  intro n
  filter_upwards [ha, pass n] with i hi hp
  rw [← hi]; exact hp

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Well
