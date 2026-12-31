module

import OAI.ArithmeticGeometry.Langlands.CycloRes
import OAI.NumberTheory.Langlands.FinPlace.Residue
public import OAI.NumberTheory.Langlands.Reel.Sunlight
public import OAI.NumberTheory.Langlands.MotionProjection

import OAI.NumberTheory.Langlands.Reel.Shutter
import OAI.NumberTheory.Langlands.MotionRational
import OAI.NumberTheory.Langlands.FinPlace.GlobalCyclo
import OAI.ArithmeticGeometry.Langlands.Word.Card

/-!
# Stock for printing
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel

open ArithmeticGeometry.Langlands
open _root_.Filter GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [StabProjection K]

private lemma read_cyclo (D : Hub) {p : Nat.Primes} (hp : p ≠ D.ℓ)
    {x : PlacePt K} (hx : x.rational = (FinPlace.ratEquiv.symm p : Place ℚ))
    {t : Multiplicative ℝ} {k : K} (m : (t,k) ∈ x.D)
    (d : ℕ) (e : t.toAdd = d * Real.log p.val) :
    D.cyc (GalCompact.gal K k) = (p.val : integers D.K)^d := by
  let v := FinPlace.ratEquiv.symm p
  let z := (ZF.rational K (.id ℚ)).symm (t,k)
  have p' : v.p = p := FinPlace.ratEquiv.apply_symm_apply _
  have h : z ∈ placeSlice K _ v (((d:ℤ):ℝ) * Real.log v.q) :=
    ⟨by rw [v.q_rat,p', Int.cast_natCast]; exact e,x,hx,m⟩
  obtain ⟨g,σ,r,u⟩ := shoot h
  have gk : ZF.gal K _ z = GalCompact.gal K k := by
    simpa [TimeGroup.gal,z] using ZF.galMap_gal K _ z
  rw [gk] at u
  have vne : (resChar v.Comp).val ≠ D.ℓ.val := by
    rw [v.resChar_comp,p']
    exact mt Subtype.ext hp
  have a : cycloQ ℚ D.ℓ.val (GalCompact.gal K k) = (p.val : ℚ_[D.ℓ.val])^d := by
    have t := congrArg (cycloQ ℚ D.ℓ.val) u
    rw [map_mul,map_mul,mul_comm (cycloQ _ _ g),mul_assoc,← map_mul,
      mul_inv_cancel,map_one,mul_one,cycloQ_galMap,
      cycloQ_of_degree vne d r,zpow_natCast,v.resCard_comp,v.q_rat,p'] at t
    exact t
  let := resAlgebra D.K
  apply Subtype.ext
  change algebraMap _ D.K (cycloQ _ _ _) = _
  rw [a,map_pow,map_natCast]
  simp

theorem stock [HasLoc K] [LocPlaced K] [LocSM1 K] [Roll.Input K]
    [PNT.EulerPNT] (sky : Sky K) :
    Stock K where
  width D := by
    refine ⟨D.ℓ.val ^ absDegree D.K,fun k => ?_⟩
    change Nat.card (Word D.K k) ≤ _
    rw [Nat.card_eq_fintype_card,Word.card,mul_comm, pow_mul]
  fine q := FinPlace.ratEquiv.symm.injective.tendsto_cofinite.eventually (sky q)
  cyclo D O := by
    filter_upwards [show ∀ᶠ p in cofinite, p ≠ D.ℓ by simp [eventually_cofinite]] with p hp
    constructor
    · have h := read_cyclo D hp (O.rational p) (O.point p).displacement_mem 1 (by
        rw [O.rational,Place.period,FinPlace.q_rat,
          show (FinPlace.ratEquiv.symm p).p = p from FinPlace.ratEquiv.apply_symm_apply p]
        simp)
      simpa only [pow_one, Origins.lift] using h
    · intro x hx k hk
      change D.cyc _ = 1
      simpa only [pow_zero] using read_cyclo D hp hx hk 0 (by simp)
  quality C _ r := (grain sky C r).quality

end OAI.NumberTheory.Langlands.Reel
