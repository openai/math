module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.ReadBid

/-!
# Record decoding through repadding
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza
open Filter

open ArithmeticIntersections Arith Supply Solo Wall DG Emission Oriel XP
set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  [Db.Law] {W : Palace S}

variable {r : Reservoir} {D : Daylight S}

variable {I : Type} {U : UFrame I} {H : Station W U}

variable [W.Installed] [Solo.Desk W] [Gusts W] [Dust.ChartKit] [GapWalk.Law] [BureauAPI] [WhAPI]
  {n : Census} (port : Port W D r n)

variable [Morning W] [Theme.GrowLaw] [BareLaw] [Pair.Illum.CoreLaw] [Pair.Illum.MotionLaw]

namespace Station

variable {c : Seal.Mode} {e : H.spool} {y : H.Y c e} {ψ : (H.readCat c).Obj → ℂ}
  {i : (H.P.seat.script.theme I).Pad U}
  {R : Cuisine.Recipe U ((H.P.seat.years I).lamp i.data) (Anchor.Plaque S)}
  {e' : (H.readFrom i R).spool} {y' : (H.readFrom i R).Y c e'}

local notation "K" => H.readFrom i R
local notation "χ" => DMap.pull (A := readCat K c) (B := H.readCat c) (H.readAlong i c) ψ

variable (s : H.Site D r) (s' : (H.readFrom i R).Site D r) (le : i.tempo ≤ H.i.tempo)
  (hc : c.up) (hψ : IsCharge (C := (H.readCat c).triCat) ψ)
include port s s' le hc hψ

private lemma heard_repad {q : H.Pulse} (clear : H.Clear D r false q)
    {b d t} :
    (K).Heard q y' χ b d t ↔ H.Heard q y ψ b d t := by
  have hχ : IsCharge (C := ((K).readCat c).triCat) χ := hψ.pull (H.readAlong i c)
  rw [heard_iff hc hχ (s'.backYHere port clear), heard_iff hc hψ (s.backYHere port clear)]
  apply and_congr_right
  intro ht
  have same : (K).rootGap y' χ q t = H.rootGap y ψ q t :=
    rootGap_repad port s s' le hc hψ clear ht
  erw [baseline_repad (y := y) (y' := y') s s' le hψ, same]

private lemma pairingTests_repad {p h α N} :
    (K).PairingTests D r p y' χ h α N ↔ H.PairingTests D r p y ψ h α N := by
  refine exists_congr fun q => and_congr_right fun clear => and_congr_right fun _ =>
    exists_congr fun _ =>
    exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun _ =>
    and_congr (heard_repad port s s' le hc hψ clear) <| or_congr ?_ ?_
  · erw [baseline_repad (y := y) (y' := y') s s' le hψ]
  · exact exists_congr fun _ => exists_congr fun _ =>
      and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun ok =>
      heard_repad port s s' le hc hψ ok

end Station

include port

theorem ReadStep.launch : ReadStep W r D where
  heard_repad s s' le hc hψ :=
    ⟨Station.baseline_repad s s' le hψ, fun _ =>
      ⟨Iff.rfl, fun ok _ _ _ => Station.heard_repad port s s' le hc hψ ok⟩⟩
  decode_repad s s' le hc hψ :=
    and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
      Station.pairingTests_repad port s s' le hc hψ

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
