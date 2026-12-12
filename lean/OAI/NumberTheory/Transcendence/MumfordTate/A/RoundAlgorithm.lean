module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.RoundSystem
public import OAI.NumberTheory.Transcendence.Eff.GLEliminate
public import OAI.NumberTheory.Transcendence.Eff.Approx
public import OAI.NumberTheory.Transcendence.MumfordTate.A.PI

/-! # Rounding algorithm

For a geometric system over ℚ with appropriate data:
* compute the group from E (and the uniform degree bound);
* search for integral semi-invariants of common weight separating
  the relevant cosets;
* use integral comparison to exactly recover their values,
  thus identifying the period orbit;
* recover also the correct component and all equations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Round

open Effective Groups Matrix

local notation "KB" => (⊥ : IntermediateField ℚ ℂ)
local macro "IX " n:ident ", " t:term : term =>
  `(ALL ($n:ident : Type) [Fintype $n] [DecidableEq $n] [ERep $n], finData $n ⟶ₑ $t)

local macro "PREP " n:ident ppSpace X:ident ppSpace ρ:ident ppSpace e:ident ppSpace W:ident
    ", " t:term : term =>
  `(IX $n, ALL ($X:ident : Sys KB $n) ($ρ:ident : GK KB →* GL $n ZHat),
      INPUT ($e:ident : $n) ($W:ident : ℕ),
      ALL _ : Prepared $X $ρ $e $W, $t)

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Integral input, denominators at any required weight. -/
def denomData (X : Sys KB n) (e : n) : ETask :=
  INPUT r, FIND d : ℕ × ℕ, Clears X.group e X.P⁻¹ r d.1 d.2

def numeric [ERep n] (X : Sys KB n) : ETask :=
  INPUT i j, apx (X.P⁻¹.val i j)

theorem oracleK_glEntries (K : IntermediateField ℚ ℂ) [ERep n] (x : GL n ℂ) :
    oracleK K (glEntries x) = glGens K (zClosureOver K {x}) := by
  rw [glGens, GLRelations_zClosureOver, oracleK]
  have : GLRelations K {x} = periodIdeal K (glEntries x) :=
    Ideal.ext fun p => by simp [mem_GLRelations, periodIdeal]
  rw [this]

@[effect]
theorem eff_degreeBound : Eff A3.degreeBound := eff_nat₂ A3.degreeBound_primrec.to_comp

@[effect]
theorem eff_componentExp : Eff A3.componentExp :=
  eff_nat_iff.mpr A3.componentExp_primrec.to_comp

variable [ESATheory]

theorem can_group [RatGenMHS] [HodgeSumMHS] :
    Can (PREP n X ρ e W, E.ComputeEquations ρ ⟶ₑ esa (· ∈ X.group)) := by
  eff_intro' n X ρ e W h +c
  eff_obtain z hz := c (A3.degreeBound (Fintype.card n) W)
  · eff
  simp only [h.mem_group_iff hz]
  esa_eff

theorem can_mt :
    Can (PREP n X ρ e W, esa (· ∈ X.group) ⟶ₑ esa (· ∈ X.mt RI.hod)) := by
  eff_intro' n X ρ e W h
  simp only [h.mem_mt_iff]
  esa_eff

theorem can_separating [Chevalley] [RatGenMHS] [RegularMu] :
    Can (PREP n X ρ e W, esa (· ∈ X.group) ⟶ₑ
      FIND z : ℕ × List (Poly n), Separates X.group e z.1 z.2) := by
  eff_intro' n X ρ e W h
  eff_search
  · obtain ⟨r,l,h⟩ := h.separators
    exact ⟨(r,l),h⟩
  · eff
  eff_intro z
  eff_apply can_semi_of_decide
  eff_apply esa.decide
  unfold Separates SemiInv weightRatio ev tau
  esa_eff

theorem can_weightRatio :
    Can (PREP n X ρ e W, denomData X e ⟶ₑ numeric X ⟶ₑ
      INPUT r p, ALL _ : SemiInv X.group e r p, esaC (weightRatio e r p X.P⁻¹)) := by
  eff_intro' n X ρ e W h +d +hx r p hp
  eff_obtain z hz := d r
  · eff
  unfold numeric at hx
  have hpow := pow_ne_zero r h.ne
  eff_obtain q hq := apx.recover_rational_complex
    (z.2 * z.1 ^ p.totalDegree)
    (mul_pos hz.2.1 (pow_pos hz.1 _))
    (weightRatio e r p X.P⁻¹)
    (by simpa only [Nat.cast_mul, Nat.cast_pow]
        using hp.cleared h.tate h.ne (jump_inv X) hz)
  · eff
  · unfold weightRatio ev tau
    unfold tau at hpow
    eff_apply apx.div ℂ _ _ hpow
    all_goals esa_eff
  rw [hq]
  esa_eff

theorem can_locus [Chevalley] [RatGenMHS] [RegularMu] :
    Can (PREP n X ρ e W, esa (· ∈ X.group) ⟶ₑ denomData X e ⟶ₑ numeric X ⟶ₑ
      esa (· ∈ zClosureOver KB {X.P})) := by
  eff_intro' n X ρ e W h
  eff_obtain z hz := can_separating n X ρ e W h
  · eff
  · eff
  · eff
  · eff
  eff_have : INPUT p, ALL _ : p ∈ z.2, esaC (weightRatio e z.1 p X.P⁻¹)
  · eff_intro p hp
    eff_apply can_weightRatio n X ρ e W h _ _ (hz.1 p hp) <;> eff
  simp only [hz.member_iff h.results.period h.tate h.ne]
  unfold weightRatio ev tau at *
  esa_eff

theorem can_numeric_entries :
    Can (IX n, ALL X : Sys KB n, numeric X ⟶ₑ INPUT i, apx (glEntries X.P i)) := by
  eff_intro' n X +hx i
  unfold numeric at hx
  eff_cases h : i.1 = true
  · eff
  · rw [show glEntries X.P i = X.P⁻¹.val i.2.1 i.2.2 from by
      rcases i with ⟨(_|_),a,b⟩
      · cases h
      rfl]
    eff
  · rw [show glEntries X.P i = X.P.val i.2.1 i.2.2 from by
      rcases i with ⟨(_|_),a,b⟩
      · rfl
      exact (h rfl).elim]
    rw [← inv_inv X.P, coe_units_inv]
    apx_map (fun a : Matrix n n ℂ => a⁻¹ i.2.1 i.2.2) X.P⁻¹.val
    · have hc : ContinuousAt (fun a : Matrix n n ℂ => a⁻¹) X.P⁻¹.val := by
        apply continuousAt_matrix_inv
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ X.P⁻¹.det.ne_zero
      exact ((show Continuous (fun a : Matrix n n ℂ => a i.2.1 i.2.2) by
        fun_prop).continuousAt).comp hc
    · eff
    · eff
    · esa_eff
    · eff_change apx (fun i j => X.P⁻¹.val i j)
      esa_eff

theorem can_branch :
    Can (PREP n X ρ e W, esa (· ∈ zClosureOver KB {X.P}) ⟶ₑ
      esa (· ∈ X.mt RI.hod) ⟶ₑ numeric X ⟶ₑ
      esa (· ∈ zClosureOver qbar {X.P})) := by
  eff_intro' n X ρ e W h
  eff_have : INPUT i, apx (glEntries X.P i)
  · eff_apply can_numeric_entries <;> eff
  eff_obtain p hp : FIND p, IsTester X p
  · eff_search
    · exact exists_tester h.results
    · eff
    · eff_intro p
      unfold IsTester
      eff_apply can_semi_and
      · esa_eff
      · eff_intro _
        eff_apply can_semi_of_decide
        eff_apply esa.decide
        esa_eff
  simp only [hp.iff h.results.period]
  esa_eff

/-- Rounding algorithm on a prepared system. -/
theorem can_round [Chevalley] [RatGenMHS] [RegularMu] [HodgeSumMHS]
    [Eliminate] :
    Can (PREP n X ρ e W,
      E.ComputeEquations ρ ⟶ₑ denomData X e ⟶ₑ numeric X ⟶ₑ
      PIOracle (glEntries X.P)) := by
  eff_intro' n X ρ e W h
  eff_have : esa (· ∈ X.group)
  · eff_apply can_group n X ρ e W h <;> eff
  eff_have : esa (· ∈ X.mt RI.hod)
  · eff_apply can_mt n X ρ e W h <;> eff
  eff_have : esa (· ∈ zClosureOver KB {X.P})
  · eff_apply can_locus n X ρ e W h <;> eff
  rw [PIOracle, oracleK_glEntries]
  eff_apply can_glGens_of_esa _ _ _ zClosed_zClosureOver definedOver_zClosureOver
  · eff
  · eff
  eff_apply can_branch n X ρ e W h <;> eff

end OAI.NumberTheory.Transcendence.MumfordTate.Round
