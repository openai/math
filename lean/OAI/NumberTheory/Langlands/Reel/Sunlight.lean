module

public import OAI.NumberTheory.Langlands.Reel.Sky
public import OAI.NumberTheory.Langlands.Reel.Grain
public import OAI.NumberTheory.Langlands.ReelLive
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocPlaced.Placed
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1
public import OAI.NumberTheory.Langlands.PNT.PNTEuler

import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.PNT.Spectrum
import OAI.NumberTheory.Langlands.PNT.Rational
import OAI.NumberTheory.Langlands.PNT.Operations
import OAI.NumberTheory.Langlands.UDual.Schur
import OAI.NumberTheory.Langlands.UnitaryDualUnit

/-!
# Sharp prime estimate for characters
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel

open MeasureTheory.Langlands
open PNT _root_.MeasureTheory _root_.Filter GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [HasLoc K]
    (q : LieQuotient K) (X : UDual q.G)

private abbrev rat (X : UDual q.G) :=
  (X.dual.toParam.comp q.proj).asRat


variable [LocPlaced K]
open Multiplicative

private lemma place_char (O : Origins K) (v : FinPlace ℚ)
    (u : ((rat q X).locFin v).Unramified) (g : goodPrime K v q.kernel) :
    primeCoeff (rat q X).locFamily.euler v = X.char (q.proj (O.lift v.p)) := by
  let P := rat q X
  have h : goodPrime K v {k | q.proj k = 1} :=
    fun _ a _ b => (q.proj_eq_one _).mpr (g _ a _ b)
  let e := ClosureHom.id ℚ
  have c : primeCoeff P.locFamily.euler v = P.char (gFrob K e v) := by
    rw [primeCoeff,ParamFamily.euler_roots,Param.locFamily_finite]
    erw [u.eulerRoots_frob,Param.sum_roots,gFrob_eq]
    rfl
  obtain ⟨t,x,r,s⟩ := LocPlaced.aFrob_mem (K:=K) e v
  have r' : (O.point v.p).rational = (v : Place ℚ) := by
    rw [O.rational,show FinPlace.ratEquiv.symm v.p = v from FinPlace.ratEquiv.symm_apply_apply v]
  obtain ⟨z,a⟩ := (PlacePt.rational_eq ..).mp (r'.trans r.symm)
  have b : q.proj x.displacement = q.proj (aFrob K e v).2 := by
    apply h.displacement_eq r
    rw [← t]; exact s
  rw [c]
  dsimp only [P,rat,Param.asRat]
  rw [Param.char_comp,Param.char_comp,Param.char_comp,X.dual.char_toParam,X.char_dual]
  change X.char (q.proj (((aFrob K e v).2 : K)⁻¹))⁻¹ = _
  rw [map_inv,inv_inv,← b,← a,h.displacement_smul r',← X.char_toParam,Param.char_conj];rfl

variable [Roll.Input K] [EulerPNT] [LocSM1 K]

private lemma sharp_char (sky : Sky K) (O : Origins K) :
    HasSharpPNT PNT.primes (fun p => X.char (q.proj (O.lift p)))
      (∫ k, X.char k ∂haarProb _) := by
  obtain ⟨S,b⟩ := Roll.Input.exists_ready (K:=K)
  obtain ⟨Z,-,e⟩ := Roll.Input.live b.records q
  obtain ⟨m,-,w⟩ := (e X).law
  have p := sharp_of_analyticLaw (e X).tempered w
    (fun _ h => Pi.single_eq_of_ne h _)
  rw [Pi.single_eq_same] at p
  classical
  have b : (∫ k, X.char k ∂haarProb _) = (X.poleNum : ℂ) := by
    simpa [UDual.poleNum] using X.char_orthonormal 1
  rw [b]
  apply HasPrimeLaw.of_rat
  apply p.congr_cofinite
  filter_upwards [LocSM1.unram (rat q X),sky q] with v u g
  exact (place_char q X O v u g).symm

lemma grain (sky : Sky K) (C : Reel K) {O} (r : C.Realizes O) :
    C.Grain := by
  intro X
  unfold phiBase
  rw [r.lift]
  exact sharp_char _ X sky O

end OAI.NumberTheory.Langlands.Reel
