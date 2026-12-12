module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.TateCyclo
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.BC
public import OAI.NumberTheory.Transcendence.Groups.Hodge.ArchTate
public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.Defs

/-!
# Tate system

Explicit full system for ℚ(1). Uses the positive standard loop
and dlog frames on Gm (dualized). Thus its archimedean period is
2πi. At p we take Fontaine's t for the corresponding roots of unity;
the period in this convention is **-t**.

That these formulas define the geometric system for Gm is separate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate
open Groups Matrix Deep Arith.Local

def tateEt (p : Nat.Primes) (σ : GQ) : GL Unit ℚ_[p] :=
  GeneralLinearGroup.map (algebraMap ℤ_[p] _) (gl1.symm (cycQ p σ))

lemma tateEt_val (p σ) : tateEt p σ () () = (cycQ p σ).val := rfl

def tatePad (p : Nat.Primes) (ι : qbar →+* Qpbar p) : GL Unit (BD p) :=
  gl1.symm (Units.mk0 (-BD.t (tateCycloCp p ι)) (neg_ne_zero.mpr (BD.t_ne _)))

lemma tatePad_val (p ι) :
    tatePad p ι () () = -BD.t (tateCycloCp p ι) :=
  rfl

/-- Explicit system ℚ(1). -/
def tateSys : Sys ⊥ Unit where
  P := hTate.P
  T
    | .hod x => hTate.T x
    | .et p σ => GeneralLinearGroup.map (stdEmb p) (tateEt p σ.val)
    | .pad p ι => hTate.P⁻¹ * GeneralLinearGroup.map (pEmbed p ι) (tatePad p ι)

lemma tateSys_restrict (K) : tateSys.restrict K RI.hod = archTate K := rfl

lemma tateSys_P : tateSys.P = hTate.P := rfl
lemma tateSys_P_apply : tateSys.P () () = tatePeriod := rfl

lemma tateSys_hod (x) : tateSys.T (.hod x) = hTate.T x := rfl
lemma tateSys_tateAction : tateSys.TateAction RI.hod := archTate_tateAction ⊥

lemma tateSys_rho (p σ) :
    tateSys.rho p σ = GeneralLinearGroup.map (stdEmb p) (tateEt p σ.val) :=
  rfl
lemma tateSys_rho_apply (p σ) :
    tateSys.rho p σ () () = stdEmb p (cycQ p σ.val).val :=
  rfl

lemma tateSys_rhoAdic (p σ) : tateSys.rhoAdic p σ = tateEt p σ.val :=
  tateSys.rhoAdic_eq_of_map rfl

lemma tateSys_pp (p ι) : tateSys.pp p ι = GeneralLinearGroup.map (pEmbed p ι) (tatePad p ι) :=
  mul_inv_cancel_left ..

lemma tateSys_ppD (p ι) : tateSys.ppD p ι = tatePad p ι :=
  tateSys.ppD_eq _ _ (tateSys_pp p ι).symm

lemma tateSys_ppD_apply (p ι) :
    tateSys.ppD p ι () () = -BD.t (tateCycloCp p ι) := by rw [tateSys_ppD, tatePad_val]

lemma tateSys_pp_apply (p ι) :
    tateSys.pp p ι () () = pEmbed p ι (-BD.t (tateCycloCp p ι)) := by
  rw [tateSys_pp, ← tatePad_val]
  rfl

end OAI.NumberTheory.Transcendence.MumfordTate
