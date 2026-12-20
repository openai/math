module
public import OAI.NumberTheory.ShaFiniteness.Initial.Setup
import OAI.NumberTheory.RankCircuits.Archive.Bands
import OAI.NumberTheory.RankCircuits.Place.Calibrate

/-!
# Define the stage
-/


noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits Square NSA Growth ScaleSeq NumberField OAI.NumberTheory.EllipticRank.Casting
set_option synthInstance.maxSize 4096

variable {κ : ℝ} {d : Script}

open InfinitePlace in
lemma complex_field (e : Invites d) : IsTotallyComplex d.K := by
  obtain ⟨i,hi⟩ := e.complex
  constructor
  intro v
  rw [← not_isReal_iff_isComplex]
  intro h
  have g := congrArg (embedding_of_isReal h) hi
  rw [map_pow,map_neg,map_one] at g
  linarith [sq_nonneg (embedding_of_isReal h i)]

lemma ramified (p : HPrime) (hp : (nf d).Ram p) :
    p ∈ Igneous.Camp.main.primes := by
  have h : p.num ≤ std ((discr d.K).natAbs : ℝ) := by
    standardize with hp
    have dv : (p.val : ℤ).natAbs ∣ (discr d.K).natAbs := Int.natAbs_dvd_natAbs.mpr hp
    rw [Int.natAbs_natCast] at dv
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero d.K)) dv
  rw [Igneous.Camp.mem_primes]
  trop

open StageSize Igneous.Camp in
private theorem limits (big : 10^12 ≤ κ) (e : Invites d) (h : Hall) (k : Kit d.K) :
    StageLimits (data κ d h ★(k) main.primes) where
  complex := by
    dsimp only [data]
    standardize; exact complex_field e
  bound_K0 := by
    change 10^12 ≤ std κ ∧ std κ ≼ 1
    exact ⟨by standardize; exact big, by trop⟩
  bar := rfl
  n := e.precision
  lanes := by
    change (hcard (lanes d h) : ℝˢ) ≤ _
    rw [show (hcard (lanes d h) : ℝˢ) = hcard h.I * (hcard d.S : ℝˢ) by
      standardize; simp [Nat.card_prod]]
    trop [e.spectators,h.bound]
  q_mem := main.standard_mem two
  small := inferInstanceAs (main.u.Light main.primes)
  num p hp := (main.mem_primes p).mp hp
  log_dg := by
    change U.Mod (hlog (nf d).dg)
    rw [show hlog (nf d).dg = std (Real.log (Module.finrank ℚ d.K)) by standardize; rfl]
    trop
  rd := by
    change U.Mod (nf d).rd
    rw [show (nf d).rd = std (rdLog d.K) by standardize; rfl]
    trop
  kit := by
    change U.Mod ((nf d).kitCost ★(k))
    rw [show (nf d).kitCost ★(k) = std k.cost by standardize; rfl]
    trop
  ram _ := ramified _

public theorem build (big : 10^12 ≤ κ) (e : Invites d) (h : Hall) :
    ∃ u : Setup, u.κ = κ ∧ u.d = d ∧ u.h = h := by
  obtain ⟨k,_⟩ := AdFrame.kit d.K
  exact ⟨⟨κ,d,h,e,big,_,_,limits big e h k,Igneous.Camp.main.standard_mem⟩,rfl,rfl,rfl⟩

end OAI.NumberTheory.ShaFiniteness.Init
