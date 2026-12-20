module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Hinge
public import OAI.NumberTheory.RankCircuits.LT.Match.Local

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

private lemma post_local (A : Amp (GL2 v.F)) :
    (A.push v.place.postG).Local {v.place} :=
  (A.within_univ.push _).mono (by
    rintro _ ⟨x,-,rfl⟩ w h
    exact Place.readG_postG_of_ne h x)

lemma eK_local : v.eK.Local {v.place} := v.post_local _

lemma eI_local : v.eI.Local {v.place} := v.post_local _

lemma Z_local : v.Z.Local {v.place} := by
  apply Local.point
  rw [P, ← Place.postG_scalar]
  exact fun w h => Place.readG_postG_of_ne h _

private lemma diag_local : (point (diagA v.P)).Local {v.place} := by
  apply Local.point
  rw [P, ← Place.postG_diagA]
  exact fun w h => Place.readG_postG_of_ne h _

lemma T_local : v.T.Local {v.place} :=
  ((v.eK_local.mul v.diag_local).mul v.eK_local).smul _

lemma U_local : v.U.Local {v.place} :=
  ((v.eI_local.mul v.diag_local).mul v.eI_local).smul _

lemma CI_local (k n : ℕ) : (v.CI k n).Local {v.place} :=
  ((v.U_local.pow _).sub (((v.Z_local.pow _).mul (v.U_local.pow _)).smul _)).mul v.eI_local

lemma adams_local (n : ℕ) : (adams n v.T v.Z).Local {v.place} := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [adams_zero, show (2 : Amp (GL2 (Ade K))) = 1 + 1 from one_add_one_eq_two.symm]
    exact (Local.one _).add (Local.one _)
  | one => rw [adams_one]; exact v.T_local
  | more n h h' =>
    rw [adams_add_two]
    exact (v.T_local.mul h').sub (v.Z_local.mul h)

lemma CS_local (k n : ℕ) : (v.CS k n).Local {v.place} :=
  ((v.adams_local _).sub (((v.Z_local.pow _).mul (v.adams_local _)).smul _)).mul v.eK_local

end Spot

end OAI.NumberTheory.RankCircuits.LT
