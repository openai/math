module

public import OAI.NumberTheory.RankCircuits.LT.Amp.WeakIwa
public import OAI.NumberTheory.RankCircuits.LT.Amp.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Ade

open Filter Topology
open XL.Auto GL2

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

open Amp

/-- Property holds for all sufficiently small finite-adelic shifts. -/
def level (K : Type) [Field K] [NumberField K] (P : GL2 (Ade K) → Prop) : Prop :=
  ∀ᶠ h in 𝓝 1, getG none h = 1 → P h

def leftLevel (K : Type) [Field K] [NumberField K] (D : Amp (GL2 (Ade K))) : Prop :=
  level K (fun h => point h * D = D)

def rightLevel (K : Type) [Field K] [NumberField K] (D : Amp (GL2 (Ade K))) : Prop :=
  level K (fun h => D * point h = D)

lemma level_iff {P : GL2 (Ade K) → Prop} :
    level K P ↔ ∀ᶠ h in 𝓝 1, getG none h = 1 → P h := Iff.rfl

lemma level_mono {P Q : GL2 (Ade K) → Prop}
    (h : level K P) (m : ∀ h, P h → Q h) : level K Q :=
  level_iff.mpr <| (level_iff.mp h).mono fun x hx e => m x (hx e)

lemma level_and {P Q : GL2 (Ade K) → Prop}
    (h : level K P) (k : level K Q) : level K (fun x => P x ∧ Q x) :=
  level_iff.mpr <| ((level_iff.mp h).and (level_iff.mp k)).mono fun _ p e => ⟨p.1 e,p.2 e⟩

variable {D : Amp (GL2 (Ade K))}

lemma level_inv {P : GL2 (Ade K) → Prop} (h : level K P) :
    level K (fun x => P x⁻¹) := by
  rw [level_iff] at *
  have t := continuous_inv.tendsto (1 : GL2 (Ade K))
  rw [inv_one] at t
  exact (t.eventually h).mono fun _ e r => e (by rw [map_inv, r, inv_one])

lemma leftLevel.mul_right (d : leftLevel K D) (A : Amp (GL2 (Ade K))) :
    leftLevel K (D * A) :=
  level_mono d (by intro h e; rw [← mul_assoc, e])

lemma rightLevel.mul_left (d : rightLevel K D) (A : Amp (GL2 (Ade K))) :
    rightLevel K (A * D) :=
  level_mono d (by intro h e; rw [mul_assoc, e])

lemma leftLevel.star (d : leftLevel K D) : rightLevel K (star D) :=
  level_mono (level_inv d) fun _ e => by simpa using congrArg Star.star e

lemma rightLevel.star (d : rightLevel K D) : leftLevel K (star D) :=
  level_mono (level_inv d) fun _ e => by simpa using congrArg Star.star e

end OAI.NumberTheory.RankCircuits.LT.Ade
