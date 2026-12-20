module
public import OAI.NumberTheory.RankCircuits.EC.Job
public import OAI.NumberTheory.RankCircuits.Igneous.Job
public import OAI.NumberTheory.RankCircuits.Square.Station
public import OAI.NumberTheory.RankCircuits.Place.API

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open Igneous NSA Growth ScaleSeq Square

abbrev Job.nf {E : EC.Env} (j : EC.Job E) : StationField := ⟨j.K⟩

variable (E : EC.Env)

/-- Station field. After standardization, its K is definitionally the job's. -/
@[internal] def field : NF := ★[j := job E](Job.nf j)

theorem field_complex : ★[k := field E](NumberField.IsTotallyComplex k.K) := by
  standardize; exact inferInstanceAs (NumberField.IsTotallyComplex (EC.Job.K _))

theorem field_i : ★[k := field E](∃ i : k.K, i^2 = -1) := by
  standardize; exact EC.Job.exists_i _


private theorem deg_est (j : EC.Job E) :
    Real.log (Module.finrank ℚ j.K) ≤ Real.log E.C + E.C * Real.log j.d := by
  have hc : (0 : ℝ) < E.C := by exact_mod_cast E.C_pos
  have hp : 0 < E.ℓ := E.ell.prop.pos
  have hc' := E.C_pos
  have hd : (0:ℝ) < ((E.ℓ ^ j.k : ℕ) : ℝ) := by positivity
  unfold EC.Job.d
  rw [← Real.log_pow, ← Real.log_mul hc.ne' (pow_pos hd E.C).ne']
  apply Real.log_le_log (by exact_mod_cast Module.finrank_pos)
  have h := Nat.le_of_dvd (by positivity) j.degree
  rw [pow_mul] at h
  exact_mod_cast h

@[trop_trigger hlog] theorem field_deg :
    0 ≤ hlog (field E).dg ∧ hlog (field E).dg ≼ J ^ 8 := by
  have h : 0 ≤ hlog (field E).dg ∧
      hlog (field E).dg ≤ std (Real.log E.C) + std (E.C : ℝ) * hlog (master E) := by
    have g := (field E).dg_ge
    standardize with g
    exact ⟨Real.log_nonneg g, deg_est E _⟩
  trop


theorem job_unram [PlaceAPI] (j : EC.Job E) (p : Nat.Primes) (hp : p ∉ E.bad) :
    Unram j.K p :=
  (PlaceAPI.unram_iff (IsAlgClosed.lift (R := ℚ)).toRingHom).mpr (j.unr hp _)

/-- Calibrated staff of the station field. -/
structure Staff where
  kit : (field E).kits
  kit_mod : (QS 200).Mod ((field E).kitCost kit)
  rd_mod : (QS 200).Mod (field E).rd
  ram (p : HPrime) : (field E).Ram p → ★(p ∈ E.bad)

theorem field_rd [PlaceAPI] : (QS 200).Mod (field E).rd := by
  have h : (field E).rd ≤
      hlog (field E).dg + std (∑ p ∈ E.bad, Real.log p.val) := by
    standardize
    exact PlaceAPI.rdLog_le _ _ (job_unram E _)
  trop

theorem field_ram [PlaceAPI] (p : HPrime) : (field E).Ram p → ★(p ∈ E.bad) := by
  standardize
  intro h
  by_contra hp
  exact job_unram E _ p hp h

theorem staffed [PlaceAPI] (hc : Calibrates) : Nonempty (Staff E) := by
  obtain ⟨d,hd⟩ := hc
  have h : ∃ t : (field E).kits, (field E).kitCost t ≤
      (2 + hlog (field E).dg + (field E).rd)^d := by
    standardize; exact hd _
  obtain ⟨t,ht⟩ := h
  refine ⟨⟨t,?_, field_rd E, field_ram E⟩⟩
  have h0 : (QS 200).Mod (2 + hlog (field E).dg + (field E).rd) := by
    trop [field_rd E]
  trop [h0.pow d]

end OAI.NumberTheory.RankCircuits.Igneous
