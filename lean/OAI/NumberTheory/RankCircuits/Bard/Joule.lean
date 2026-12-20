module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Bard.Pigment
public import OAI.NumberTheory.RankCircuits.Bard.Listen
public import OAI.NumberTheory.RankCircuits.Harp.Peep

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Archive

open MW Arena ScaleSeq
variable [PlaceAPI] [SQ.Passage] (z : Archive) [z.Ukulele]

open scoped Square.CastFees
local notation "ρ" => topS.res

open Harp Sync
open scoped Cabinet

local notation "C" => z.harpCab
local notation "R" => z.harpRotor
local notation "G" => z.main.G
local notation "g" => gS.v

theorem harpPrice_fine : Fine z.E gS harpPrice := by trop

abbrev jouleFee (u : Rod z.E) (t : Pick z.E) :=
  z.peep u t harpPrice

theorem jouleFee_ping (u t) : z.jouleFee u t = z.ping (probeLine u t) harpPrice :=
  z.peep_literal _ _ (by trop)

theorem mute_jouleFee {u t} (p : Blue t) : Loss.Mute z.coinSounds (z.jouleFee u t) := by
  rw [jouleFee_ping]
  exact (Loss.mute_owe (show z.sound (probeLine u t) ∈ z.coinSounds from ⟨_,⟨_,_,p,rfl⟩,rfl⟩) _).smul _

open Score in
theorem mute_rate (r t) : Loss.Mute z.coinSounds (z.harp.dense (j z.E r t)) := by
  have h (s) : (stem z.E r t s).Uses (fun i => z.sound (noteLine i) ∈ z.coinSounds) := by
    intro b
    refine Range.chord _ _ _ fun _ _ _ => ?_
    rw [noteLine_probe]
    exact ⟨_,⟨_,_,basic_blue ..,rfl⟩,rfl⟩
  exact z.range_mute _ (Uses.scale _ _ (Uses.add
    (Uses.scale _ _ (Uses.sum _ _ fun _ => h _)) (Uses.sum _ _ fun _ => h _)) _)

namespace Bale

variable {z} (x : z.Bale)

def joule (u : Rod z.E) (t : Pick z.E) := (z.jouleFee u t x.face).val

def spark (u : Rod z.E) (b : Bool) := x.joule u (basicPick z.E (std b))

/-- Both test prices controlled at the bale. -/
def Crackles (u : Rod z.E) := ∀ b, gS.Mod (x.spark u b)

theorem joule_nn (u t) : 0 ≤ x.joule u t := by
  unfold joule; exact_mod_cast Loss.nonneg _ _

theorem spark_nn (u b) : 0 ≤ x.spark u b := x.joule_nn _ _

theorem energy (u) {t} (p : Blue t) :
    ((R).energy u t x.flag).val =ₐ[g] x.joule u t := by
  let v := probeLine u t
  have e : (C).probe u t = v := by unfold v; standardize; rfl
  rw [Rotor.energy,e,joule,jouleFee_ping]
  change ((R).p * (C).fee hiSlot x.flag v).val =ₐ[_] (z.ping v harpPrice x.face).val
  rw [harpP,z.ping_fee _ (by trop) (by trop)]
  have h : ((C).fee hiSlot x.flag v).val =ₐ[topS.v] ((z.sound v x.face).owe x.face 0).val :=
    x.fee_bronze ⟨_,_,p,rfl⟩
  xrtrop only [h]

theorem pulse (u b) : ((R).pulse u b x.flag).val =ₐ[g] x.spark u b :=
  x.energy u (basic_blue ..)

theorem crackles_iff (u) :
    x.Crackles u ↔ ∀ b, (R).pulse u b x.flag ≼ₐ[(R).B] 1 := by
  rw [harpB]
  exact forall_congr' fun b => by rtrop only [x.pulse u b]

theorem ready (u) :
    (R).Ready u x.flag ↔ gS.Mod x.cost ∧ x.Crackles u := by
  rw [crackles_iff]
  have e : gS.Mod x.cost ↔ z.harpStage.height x.flag ≼ₐ[(R).B] 1 := by
    rw [harpB]; unfold cost; rtrop
  rw [e]; exact ⟨fun h => ⟨h.height,h.pulse⟩, fun h => ⟨h.1,h.2⟩⟩

variable {x} {y w : z.Bale} {u : Rod z.E}

theorem Crackles.play (p : x.Crackles u) {v} (a : (C).Works v) :
    (x.move ((C).play hiSlot v)).Crackles u := by
  rw [crackles_iff] at *
  intro b
  change (R).p * (C).fee hiSlot (((C).play hiSlot v).move x.flag) ((C).basic u b) ≼ₐ[_] 1
  rw [Cabinet.fee_move z.harp_live a ((C).works_basic u b).soft]
  exact p b

theorem Drinks.crackles (d : Drinks x y w) (p : x.Crackles u) (q : y.Crackles u) :
    w.Crackles u := by
  intro b
  have l : w.spark u b ≤ (x.spark u b + y.spark u b)/2 := by
    unfold spark joule
    exact_mod_cast d _ (z.mute_jouleFee (basic_blue ..))
  trop only [p b,q b,l,w.spark_nn u b]

end Bale

end Archive
end OAI.NumberTheory.RankCircuits
