module
public import OAI.NumberTheory.RankCircuits.Glaze.Congruence
public import OAI.NumberTheory.RankCircuits.Harp.Shield
public import OAI.NumberTheory.RankCircuits.MW.VerPrice
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Bard.Loft
public import OAI.NumberTheory.RankCircuits.Hearth.Play
public import OAI.NumberTheory.RankCircuits.Harp.Unison
public import OAI.NumberTheory.RankCircuits.Harp.DrivePerm

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Archive

open MW Arena ScaleSeq
variable [PlaceAPI] [SQ.Passage] (z : Archive) [z.Ukulele]

open scoped Square.CastFees
local notation "ρ" => topS.res

open Harp Dynamo Hearth

abbrev tinSounds : Set z.Z.Aut := {i | ∃ a, i = z.sound (noteLine a)}

theorem mute_tinDense (s) : Loss.Mute z.tinSounds (z.harp.dense s) :=
  z.range_mute _ (fun i _ => ⟨i,rfl⟩)

open SQ

private theorem sky_free {A} {i : z.Z.carrier.Aut} (e : i.hom = z.main.ver hiSlot A)
    (price : topS.Tiny (z.main.price A)) : z.harpStage.Free topS i := by
  have p : z.main.u.Mod (z.main.price A) := by trop
  have b := ver_price z.harpSQ z.harpStage.ok (x:=0) (by trop) z.harpSQ.ready_coat p
  rw [←e] at b
  have c : ((z.harpSQ.body hiSlot 0).pole (z.harpSQ.body hiSlot 0) i).val ≤ₐ[z.main.u.v]
      z.main.price A * hiSlot.nu := b.pole
  have m : z.harpStage.D.mult.val * hiSlot.nu ≼ 1 := by
    change (z.main.G.res (1 / hiSlot.nu)).val * hiSlot.nu ≼ 1
    rtrop
  refine ⟨by trop,?_⟩
  rtrop only [c,m,price,(z.harpSQ.body hiSlot 0).pole_nonneg (z.harpSQ.body hiSlot 0) i]

-- Leak comparison as in Rocket.Dock.
theorem house_drive {A} (a : NF.Audition A)
    (m : NF.price A / z.main.n ≺ₐ[topS.v] hiSlot.mu) (x) :
    z.house (z.driveAux A x) = z.house x := by
  have t : topS.Tiny (z.main.price (z.mainLift A)) := by
    unfold Params.price
    trop [z.mainLift_clone.price A,NF.price_nonneg (z.mainLift A)]
  let i : z.Z.carrier.Aut :=
    ⟨_,z.main.ver_full (by trop) (by trop) (z.mainLift_clone.full a.full)⟩
  have h (y) : (z.driveAux A x).owe y 0 = (z.Z.act i x).owe y 0 := by
    refine (Arena.Obj.leak_eq_owe (V:=z.Z) (W:=z.Z) _ rfl x y).symm.trans
      (Eq.trans ?_ (Arena.Obj.leak_eq_owe (V:=z.Z) (W:=z.Z) i rfl x y))
    rw [z.pilotZ_hom a]
    refine x.leak_congr_obs y (z.packed_eq_ver ?_ m)
    change hiSlot.mu ≼ₐ[topS.v] ((z.main.X hiSlot).volumeUnit).val
    have d : (z.main.X hiSlot).dim = _ := z.main.dim_V (by trop)
    rtrop [(z.main.X hiSlot).dim_le_volumeUnit]
  rw [show z.driveAux A x = z.Z.act i x by
    apply le_antisymm
    · simpa using h (z.Z.act i x)
    · simpa using (h (z.driveAux A x)).symm]
  exact house_invariant (z.sky_free rfl t) _

theorem house_sounds : ∀ i ∈ z.tinSounds, ∀ X, z.house (i X) = z.house X := by
  rintro _ ⟨a,rfl⟩
  exact z.house_drive (audition_note a) (by trop [price_note a])

variable {z} {L : Loss z.Z} {X Y : z.Z.Pt}

theorem ClearHarp.motion (h : z.ClearHarp X) (s) : z.ClearHarp (z.motion s X) :=
  clearHarp_house.mpr ((z.house_drive ((z.k.audition_pm (moveActor z.E s)).awaken) (by
    let f := moveActor z.E s
    change NF.price (awaken z.E (z.k.pm f)) / _ ≺ₐ[_] _
    trop [(awaken_clone z.E).price (z.k.pm f),z.k.price_pm f,NF.price_nonneg (awaken z.E (z.k.pm f))]) _).trans h.house)

theorem heat_house (m : Loss.Mute z.tinSounds L) (w : Weights) (Z) :
    z.house.envelope.D (L.prox w Z) ≤ w.E (fun i => z.house.envelope.D (Z i)) :=
  z.house.envelope.prox_innovation w Z L (fun x => by
    simpa only [Weights.E_const, Loss.prox_diag] using m.prox z.house_sounds .unary (fun _ => x))

private theorem recover_heat (h : z.ClearHarp X)
    (e : z.house.envelope.D Y ≤ z.house.envelope.D X) : z.ClearHarp Y := by
  rw [clearHarp_house, ← Loss.envelope_zero] at h ⊢
  cash

theorem ClearHarp.prox (h : z.ClearHarp X) (m : Loss.Mute z.tinSounds L) :
    z.ClearHarp (L.prox .unary (fun _ => X)) := by
  apply recover_heat h
  simpa only [Weights.E_const] using heat_house m .unary (fun _ => X)

theorem ClearHarp.trail (h : z.ClearHarp X) {p} (t : z.harp.Trail p X Y) : z.ClearHarp Y := by
  apply recover_heat h
  refine t.principle (by trop) _ (by legal) ?_
  intro d w Z P g; rw [g.eq]
  exact heat_house (z.mute_tinDense _) w Z

end Archive
end OAI.NumberTheory.RankCircuits
