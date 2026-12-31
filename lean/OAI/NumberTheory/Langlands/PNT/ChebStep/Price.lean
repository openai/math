module

public import OAI.NumberTheory.Langlands.PNT.DiffEst
public import OAI.NumberTheory.Langlands.PNT.ChebStep
public import OAI.NumberTheory.Langlands.PNT.PNTEuler
public import OAI.NumberTheory.Langlands.HeckeChar.Euler

/-!
# Pricing abelian extensions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT.ChebStep

open Real Module _root_.NumberField
open scoped IsMulCommutative Classical

/-- Finite-order character shifts and GRH input. -/
structure SharpInput : Prop where
  finite (F : Type) [Field F] [NumberField F] (η : HeckeChar F) (h : IsOfFinOrder η) :
    Admissible η.euler (if η = 1 then 1 else 0) ∧ OnLine η.euler ∧
    η.euler.shifts.card ≤ finrank ℚ F ∧ ∀ μ ∈ η.euler.shifts, ‖μ‖ ≤ 1

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K]

/-- Local conductor control. Only needed for uniform estimates. -/
def Cheap (K : Type) [Field K] [NumberField K] [Algebra F K] (η : HeckeChar F) : Prop :=
  ∀ (v : FinPlace F) (w : FinPlace K), w.restrict (algebraMap F K) = v →
    (η.localComponent v.toPlace).conductor * w.ramIdx F ≤ 4 * absDiffExp w.Comp

def Reciprocity : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsAbelianGalois F K], ∃ P : ClassQuotient F Gal(K/F), P.Frobenius
def PricedReciprocity : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsAbelianGalois F K],
    ∃ P : ClassQuotient F Gal(K/F), P.Frobenius ∧ ∀ χ, Cheap K (P.char χ)

variable [DiffEst.Inputs]

private theorem ram : RamSum := fun s => DiffEst.sum_ram s

theorem qualitative [IdealTheorem]
    (hc : ∀ (F : Type) [Field F] [NumberField F] (η : HeckeChar F), IsOfFinOrder η →
      HasPNT (ideals F) η.atPrime (if η = 1 then 1 else 0))
    (r : Reciprocity) :
    Chebotarev where
  standard := fixed ram (by
    intro E K _ _ _ _ _ _
    obtain ⟨P,hp⟩ := r E K
    exact ⟨P,hp,fun χ => hc E _ (P.finiteOrder χ)⟩)

variable {η : HeckeChar F} {X : ℝ}

private theorem conductorNorm (h : Cheap K η) :
    log η.conductorNorm ≤ 4 * finrank ℚ F * logRD K := by
  let m (v : FinPlace F) := (η.localComponent v.toPlace).conductor
  let q (v : FinPlace F) := v.q ^ m v
  change log (∏ᶠ v, q v : ℕ) ≤ _
  by_cases hs : (Function.mulSupport q).Finite
  · rw [finprod_eq_prod_of_mulSupport_subset _ (s := hs.toFinset) (by simp),
      Nat.cast_prod, log_prod (fun v _ => Nat.cast_ne_zero.mpr (pow_ne_zero _ v.q_pos.ne'))]
    simp only [q,Nat.cast_pow,log_pow]
    exact DiffEst.charge _ _ (by norm_num) (fun v _ w e => by exact_mod_cast h v w e)
  · rw [finprod_of_not_hasFiniteMulSupport hs, Nat.cast_one, log_one]
    have := logRD_nonneg K
    positivity

theorem conductor (h : Cheap K η) :
    log η.euler.conductor ≤ 5 * finrank ℚ F * logRD K := by
  have hp := abs_pos.mpr (Int.cast_ne_zero (α := ℝ) |>.mpr (discr_ne_zero F))
  rw [η.euler_conductor, log_mul hp.ne'
    (Nat.cast_ne_zero.mpr η.conductorNorm_pos.ne')]
  have hm := (div_le_iff₀ (Nat.cast_pos.mpr finrank_pos)).mp (DiffEst.mono F K)
  linear_combination hm + conductorNorm h

omit [DiffEst.Inputs] in
private theorem shifts (s : Multiset ℂ) (h : ∀ μ ∈ s, ‖μ‖ ≤ 1) :
    (s.map (fun μ => log (2 + ‖μ‖))).sum ≤ 2 * s.card := by
  induction s using Multiset.induction with
  | empty => simp
  | @cons μ s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    linarith [log_le_sub_one_of_pos (show 0 < 2 + ‖μ‖ by positivity),
      h μ (Multiset.mem_cons_self ..), ih (fun a ha => h _ (Multiset.mem_cons_of_mem ha))]

private theorem cost {b : ℕ} (hb : b ≤ 1)
    (h : Cheap K η) (hd : η.euler.shifts.card ≤ finrank ℚ F)
    (hs : ∀ μ ∈ η.euler.shifts, ‖μ‖ ≤ 1)
    (hX : 1 ≤ X) :
    logCost η.euler + sizeCost η.euler b 1 * (1 + log X) ≤
      6 * finrank ℚ F * (logRD K + (1 + log X)) := by
  have hd' : (η.euler.shifts.card : ℝ) ≤ finrank ℚ F := by exact_mod_cast hd
  have l : logCost η.euler ≤ 5 * finrank ℚ F * logRD K + 2 * finrank ℚ F := by
    rw [logCost, max_eq_left (log_nonneg η.one_le_euler_conductor)]
    exact add_le_add (conductor h)
      ((shifts _ hs).trans (mul_le_mul_of_nonneg_left hd' (by norm_num)))
  have n : 1 ≤ (finrank ℚ F : ℝ) := by exact_mod_cast finrank_pos
  have s : sizeCost η.euler b 1 ≤ 4 * finrank ℚ F := by
    rw [sizeCost, Nat.cast_one]
    linarith [show (b:ℝ) ≤ 1 by exact_mod_cast hb]
  have hl := log_nonneg hX
  have hs' := mul_le_mul_of_nonneg_right s (show 0 ≤ 1 + log X by positivity)
  refine (add_le_add l hs').trans ?_
  nlinarith [logRD_nonneg K]

theorem price [EulerPNT] (g : SharpInput) (r : PricedReciprocity) :
    ∃ C : ℝ, 0 < C ∧ Price C := by
  obtain ⟨C,hC,u⟩ := EulerPNT.uniform
  refine ⟨6*C, by positivity, ?_⟩
  intro E K _ _ _ _ _ _
  obtain ⟨P,hp,h⟩ := r E K
  refine ⟨P,hp,?_⟩
  intro χ X hX
  obtain ⟨a,o,d,s⟩ := g.finite E _ (P.finiteOrder χ)
  let b : ℕ := if P.char χ = 1 then 1 else 0
  have hb : b ≤ 1 := by unfold b; split <;> decide
  have be : (b:ℂ) = if P.char χ = 1 then 1 else 0 := by unfold b; split <;> simp
  rw [← be]
  refine (u a o (fun v => LocalChar.card_roots_le _) X hX).trans ?_
  have := log_nonneg hX
  refine (mul_le_mul_of_nonneg_left (cost hb (h χ) d s hX) (by positivity)).trans_eq ?_
  unfold bill
  ring

theorem quantitative [Chebotarev] [EulerPNT] [SharpPrimeTheorem]
    (g : SharpInput) (r : PricedReciprocity) :
    SharpChebotarev where
  toDiscBound := DiffEst.disc
  uniform := by
    obtain ⟨C,hC,p⟩ := price g r
    exact ⟨_,by linarith,uniform ram hC.le p⟩

end OAI.NumberTheory.Langlands.PNT.ChebStep
