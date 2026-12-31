module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Commission
public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Press
public import OAI.NumberTheory.Langlands.LatticeModifications.Table
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Serves
import OAI.NumberTheory.Langlands.LatticeModifications.Zither.Plans.Economics

/-!
# Mixed wages and budget caps

Focus the commission at the station's patch. Carrier geometry
stays on the full mask; prices restricted, including allowance
in capacity step.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
open Filter

open ArithmeticIntersections Arith Supply Solo Wall
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {I : Type} {U : UFrame I} (H : Station W U)

variable {H} {D : Daylight S} {r : Reservoir}
variable {c : Seal.Mode} {C : Worth.Patch S}
local notation "T" => H.table c C
local notation "π" => H.toPulse c C

variable {X Y : H.Pulse}
local notation "vs" => fun b => cond b X.v Y.v
local notation "lights" => H.P.uplights (fun b => cond b X.o Y.o) I
local notation "focus" => C.focus (H.plans.harp.zoom vs)
local notation "cal" => (H.P.vol ^ 2)⁻¹

variable (c C X Y) in
private abbrev license : Prop :=
  Medallion.Treats (f := H.star) H.σ H.a H.recipe (π Y).k (π X).k
    ((T).price (π Y)) ((T).price (π X)) ((T).cross (π X) (π Y)) focus lights cal

omit [VelocityKit] in
private lemma j_one : (H.plans.harp.j : ℝ) = 1 := Rat.cast_one

private lemma treats
    (h : H.Endorsed D r C) (broker : Stay.Commission W r D)
    (cx : H.Clear D r true X) (cy : H.Clear D r false Y) : license c C X Y where
  strait := rfl
  aperture _ := rfl
  left := rfl
  right := rfl
  treaty := by
    have e := broker H.P H.g H.t H.θ H.plans vs (fun b => cond b X.o Y.o)
      h.scene h.fair.harmonious h.fair.sparks
      (fun b => by cases b; exact cy; exact cx) h.bond
    exact e
  left_fee q z _ Ω := (H.plans.excise H.P rfl Y.v q z (C.crop Ω)).symm
  right_fee q z _ Ω := (H.plans.excise H.P rfl X.v q z (C.crop Ω)).symm
  cont i z Ω := (H.plans.harp.continuous_xi (vs i) (C.crop Ω)
    continuous_id (continuous_const (y := z))).continuousOn
  crosses _ _ _ _ _ _ hx := by
    obtain ⟨⟨a, ha, a1, b, u⟩, s⟩ := hx
    exact ⟨⟨a, ha, a1, b, by rw [j_one]; exact u⟩, s⟩

omit [VelocityKit] in
private lemma allowance {q b d Ω δ} (hw : (T).wall (π X) (π Y) q b d Ω δ) :
    ∃ y, (focus).allow true q b d Ω y ∧ cal * y = δ := by
  obtain ⟨pb, pd, w, sub, ⟨a, pa, a1, g, u⟩, s, rfl⟩ := hw
  have sub' : closure (C.crop Ω).carrier ⊆ closure Ω.carrier :=
    by apply closure_mono; exact C.crop_le Ω
  exact ⟨_, ⟨pb, pd, w, sub, ⟨a, pa, a1, g, by rw [j_one]; exact u⟩, fun x hx => s x (sub' hx), rfl⟩,
    H.plans.excise H.P rfl w q d (C.crop Ω)⟩

omit [VelocityKit] in
private lemma ample (e : license c C X Y) : (T).Ample (π X) (π Y) := by
  intro q b d Ω δ hw
  obtain ⟨y, a, rfl⟩ := allowance hw
  exact e.cap (fun x l => e.treaty.capacity true q b d Ω y x l a)

lemma Endorsed.mixed (h : H.Endorsed D r C)
    (broker : Stay.Commission W r D)
    (cool : (H.sky c C D r X).Cool)
    (cx : H.Clear D r true X) {y} (cy : (H.sky c C D r X).y y) :
    Medallion.Coined (f := H.star) (T).buttons (T).s H.σ H.a H.recipe y.k (π X).k
        ((T).price y) ((T).price (π X)) ((T).cross (π X) y) ∧
      (T).Ample (π X) y := by
  have b := cool.backedY cy
  obtain ⟨Y, cy, rfl⟩ := cy
  have e : license c C X Y := treats h broker cx cy
  exact ⟨⟨b, cool.backedX, _, _, _, e⟩, ample e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
