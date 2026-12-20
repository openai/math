/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.CodeRun
public import OAI.NumberTheory.RankCircuits.Dynamo.Initialize

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

/-- Working domain. -/
@[internal] def Here (t : ℝˢ) := |t| ≤ clockCap/4
@[internal] def Deep (t : ℝˢ) := |t| ≤ clockCap/5

@[trop_unfold] def pull : 𝕜 := ρ damp

variable {t s : ℝˢ}

theorem Here.wide (h : Here t) : |t| ≤ clockCap/2 := by unfold Here at h; trop

theorem Deep.here (d : Deep t) (n : |s - t| ≤ 8*T) : Here s := by
  unfold Here; unfold Deep at d; trop

/-- A slowly varying upper bound. -/
structure Envelope (B : ℝˢ → 𝕜) : Prop where
  coded : Code B
  legal_B : Legal B
  pos {t : _} : Here t → 0 < B t
  ratio {t s : _} : Deep t → |s - t| ≤ 8*T → B s ≤ (1 + pull^2)*B t
  deep {t : _} : Here t → B t ≤ ρ (W^8) → Deep t

/-- Boundary cushion. -/
def snow (t : ℝˢ) := readout ((1+ |t|/W^3)^128 / W^64)

@[legal] theorem legal_snow : Legal snow := by unfold snow; legal

private theorem snow_ratio (n : |s - t| ≤ 8*T) :
    (1 + |s|/W^3)^128 ≤ (1 + damp^2)*(1 + |t|/W^3)^128 := by
  let f u := 1 + |u|/W^3
  have le : (1 + -(1/W))*f s ≤ f t := by unfold f; xtrop [8*T/W^3]
  have z := pow_le_pow_left₀ (by unfold f; trop) le 128
  rw [mul_pow] at z
  have a := one_add_mul_le_pow (show -2 ≤ -(1/W) by trop) 128
  push_cast at a
  have : 1 ≤ (1 + damp^2)*(1 + -(1/W))^128 := by xtrop only [a]
  change f s^128 ≤ (1 + damp^2)*f t^128
  xtrop only [z,this,(1 + damp^2)*((1 + -(1/W))^128 * f s^128)]

theorem envelope_snow : Envelope snow where
  coded := encodeRes (fun t => smallClamp ((1+ |t|/W^3)^128 / W^64))
    (fun _ => by unfold smallClamp; trop)
  legal_B := legal_snow
  pos := by unfold Here snow; intros; rtrop
  ratio {t s} d n := by
    have := d.here n
    have a := snow_ratio n
    unfold snow
    unfold Here at this
    unfold Deep at d
    have b : (1 + |s|/W^3)^128 / W^64 ≤
        (1+damp^2)*((1 + |t|/W^3)^128 / W^64) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right a (by trop)
    rw [readout_eq (by trop), readout_eq (by trop)]
    rw [show 1+pull^2 = ρ (1+damp^2) by xrtrop only]
    rw [← Scale.res_mul (by trop) (by trop)]
    rtrop only [b,d,this]
  deep := by unfold Here snow Deep; intros; rtrop

theorem snow_small (b : |t| ≤ 2*horizon) : snow t ≤ ρ (1/W^60) := by
  unfold snow; rtrop

theorem Envelope.add {B} (h : Envelope B) {c} (a : 0 ≤ c) :
    Envelope (fun t => c + B t) where
  coded := CodeRel.expand h.coded (fun _ _ => congrArg (c+·))
  legal_B := by have l : Legal B := h.legal_B; legal
  pos d := by cash [h.pos d]
  ratio d n := by cash [h.ratio d n]
  deep d _ := h.deep d (by cash)

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj}

theorem Voice.codeDD (v : Voice E V)
    {I : NSA.Obj.{0}} {e f : I → Template} {t : I → ℝˢ} (P : I → Prop) (g : I → topS.R)
    (he : IsInternal e) (hf : IsInternal f) (ht : IsInternal t)
    (hg : CodeRel (fun i j => P i → P j → g i = g j)) :
    CodeRel (fun i j => P i → P j →
      (v.knot (e i) (t i)).d (v.knot (f i) (t i)) - g i =
      (v.knot (e j) (t j)).d (v.knot (f j) (t j)) - g j) := by
  obtain ⟨e,rfl⟩ := he; obtain ⟨f,rfl⟩ := hf; obtain ⟨t,rfl⟩ := ht
  let c (e : I ⟶ᵢ fixed Spec.Term) : Code (fun i => v.knot (e i) (t i)) :=
    CodeRel.expand (v.D.codeRun (fun i => e i) (fun _ => 0) (fun i => Fuel.one v.row (t i))
      (fun i => Template.terminal (e i))) (fun _ _ h => congrFun h v.X)
  code_via [c e,c f,hg]
  intro i j a b d p q; rw [a,b,d p q]

end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
