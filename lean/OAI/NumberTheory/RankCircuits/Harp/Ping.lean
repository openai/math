/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Unison
public import OAI.NumberTheory.RankCircuits.Harp.Noise
public import OAI.NumberTheory.RankCircuits.Harp.Combine
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096

namespace Harp

/-- Legal transfer on numbers up to the headroom scale. -/
@[trop_unfold] def tuning (x : ℝˢ) : topS.R :=
  topS.res (max (-topS.v) (min topS.v x))

@[legal] theorem legal_tuning : Legal tuning := by
  change Legal (fun x => topS.res' (max (-topS.v) (min topS.v x)) (by trop))
  legal

theorem tuning_eq {x} (m : alto.Mod x) : tuning x = topS.res x := by rtrop

@[simp] theorem tuning_zero : tuning 0 = 0 := by rtrop
@[simp] theorem tuning_one : tuning 1 = 1 := by rtrop

theorem tuning_pos {x} (p : 0 ≤ x) : 0 ≤ tuning x := by rtrop

variable {I : NSA.Obj.{0}} {E : EC.Env} {g : Scale}

theorem Priced.vivid {T : Pick E} (h : Priced T) (r : Rod E) :
    Vivid (probeLine r T) := ⟨h r,ringing_probe _ _⟩

theorem Pool.Valid.vivid {P : Pool E I} {u} (h : P.Valid g u) :
    Vivid (P.line u) := h.priced.vivid _

end Harp

namespace Archive

open Arena Dynamo Harp
variable (z : Archive) [z.Ukulele]

/-- Literal probe charge on a spectral line:
leakage divided by double the rate (see `ping_noise` for range conditions). -/
def ping (u : Line z.E) (q : ℝˢ) : Loss z.Z :=
  tuning ((2*q)⁻¹) • Loss.owe (z.sound u) 0

@[legal] theorem legal_ping : Legal z.ping := by unfold ping; legal

theorem mute_ping {u} (a : Vivid u) (q) : Loss.Mute z.sounds (z.ping u q) :=
  (Loss.mute_owe (z.mem_sounds a) _).smul _

theorem ping_fee (u) {q} (p : 0 ≤ q) (m : alto.Mod q⁻¹) (X) :
    z.ping u q X = topS.res ((2*q)⁻¹) * (z.sound u X).owe X 0 := by
  rw [ping,Loss.smul_apply,Loss.owe_apply,min_self,tuning_eq (by rtrop),max_eq_left (by rtrop)]

theorem ping_noise {u} (a : Vivid u) {q} (p : 0 ≤ q)
    (m : alto.Mod q⁻¹) (X) :
    z.ping u q X = topS.res ((2*q)⁻¹) * z.noise u X X := by
  rw [z.ping_fee _ p m,z.noise_sound a]

end Archive
end OAI.NumberTheory.RankCircuits
