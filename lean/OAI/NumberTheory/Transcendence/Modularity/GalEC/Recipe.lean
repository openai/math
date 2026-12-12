module

public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Unram
public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Good

/-!
# A polynomial recipe for local factors from traces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open Arith Arith.Local

namespace Recipe

variable {q : Nat.Primes} {R S : Type} [CommRing R] [CommRing S]

def Unip (t : GQp q → R) : Prop := ∀ g ∈ inertia q, t g = 2

/-- Local polynomial determined by traces. -/
inductive Fits (t : GQp q → R) : R × R → Prop
  | additive (h : ¬ Unip t) : Fits t (0,0)
  | mul {a : R} (h : Unip t) (ha : a ^ 2 = 1)
      (hf : t (Frob q) = a * (q.val + 1)) : Fits t (a,0)
  | good (h : Unip t) (hf : t (Frob q) ^ 2 ≠ (q.val + 1 : R) ^ 2) :
      Fits t (t (Frob q), q.val)

lemma Fits.map {t : GQp q → R} {c} (h : Fits t c)
    (i : R →+* S) (hi : Function.Injective i) :
    Fits (i ∘ t) (i c.1, i c.2) := by
  have he : Unip (i ∘ t) ↔ Unip t := by
    simp only [Unip, Function.comp_apply, ← map_ofNat i 2, hi.eq_iff]
  cases h with
  | additive hn => simpa only [map_zero] using Fits.additive (he.not.mpr hn)
  | mul hu ha hf =>
    simp only [map_zero]
    exact .mul (he.mpr hu) (by rw [← map_pow, ha, map_one])
      (by simp [Function.comp, hf])
  | good hu hf =>
    simp only [map_natCast]
    exact .good (he.mpr hu) (by simpa using hi.ne hf)

lemma Fits.unique [IsDomain R] [CharZero R]
    {t : GQp q → R} {c d} (h : Fits t c) (h' : Fits t d) : c = d := by
  have e {a : R} (ha : a ^ 2 = 1) (hf : t (Frob q) = a * (q.val + 1)) :
      t (Frob q) ^ 2 = (q.val + 1 : R) ^ 2 := by rw [hf,mul_pow,ha,one_mul]
  cases h <;> cases h'
  all_goals try rfl
  all_goals try contradiction
  · rename_i ha hf _ _ _ hf'
    have hn : (q.val : R) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [mul_right_cancel₀ hn (hf.symm.trans hf')]
  · rename_i ha hf _ hn
    exact (hn (e ha hf)).elim
  · rename_i hn _ _ ha hf
    exact (hn (e ha hf)).elim

end Recipe

open WeierstrassCurve IsLocalRing

/-- A local integral equation with elliptic generic fiber. -/
structure Equation (q : Nat.Primes) where
  M : WeierstrassCurve ℤ_[q]
  elliptic : (M.map (algebraMap ℤ_[q] ℚ_[q])).IsElliptic

namespace Equation

variable {q : Nat.Primes} (e : Equation q)

def generic : EC ℚ_[q] :=
  have := e.elliptic
  ⟨e.M.map (algebraMap ℤ_[q] ℚ_[q])⟩

def reduction := e.M.map (residue _)

def red (p : Nat.Primes) : ℤ_[p] × ℤ_[p] :=
  ((redPair e.reduction).1,(redPair e.reduction).2)

abbrev t (p : Nat.Primes) : GQp q → ℤ_[p] := e.generic.trTate p

def Fits (p : Nat.Primes) : Prop := Recipe.Fits (e.t p) (e.red p)

lemma delta_iff : e.reduction.Δ ≠ 0 ↔ IsUnit e.M.Δ := by
  rw [reduction, map_Δ, ← isUnit_iff_ne_zero, isUnit_map_iff]

lemma c4_iff : e.reduction.c₄ ≠ 0 ↔ IsUnit e.M.c₄ := by
  rw [reduction, map_c₄, ← isUnit_iff_ne_zero, isUnit_map_iff]

lemma additive {p} (hd : ¬ IsUnit e.M.Δ) (hc : ¬ IsUnit e.M.c₄)
    (hn : ¬ Recipe.Unip (e.t p)) : e.Fits p := by
  rw [Fits, red, redPair, ite_eq_right (mt e.delta_iff.mp hd), ite_eq_right (mt e.c4_iff.mp hc)]
  simpa using Recipe.Fits.additive hn

open Unram

private theorem val_closed {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] : IsIntegrallyClosedIn R K :=
  inferInstance

lemma unram_semistable (he : Economical ℚ_[q] e.M)
    (N : WeierstrassCurve (O q)) (hN : IsUnit N.Δ ∨ IsUnit N.c₄)
    (w : VariableChange (unram q))
    (hw : w • N.map (inj q) = e.generic.toWeierstrassCurve.map (Unram.incl q)) :
    (IsUnit N.Δ → IsUnit e.M.Δ) ∧ (IsUnit N.c₄ → IsUnit e.M.c₄) := by
  have : IsIntegrallyClosedIn (O q) (unram q) := val_closed
  obtain ⟨v,-,hv⟩ :=
    (economical_of_semistable (unram q) hN).change he.unramified w hw
  rw [← isUnit_map_iff (algebraMap ℤ_[q] (O q)) e.M.Δ, ← map_Δ,
      ← isUnit_map_iff (algebraMap ℤ_[q] (O q)) e.M.c₄, ← map_c₄, ← hv,
      variableChange_Δ, variableChange_c₄]
  exact ⟨IsUnit.mul (Units.isUnit _ |>.pow _), IsUnit.mul (Units.isUnit _ |>.pow _)⟩

lemma j_delta :
    e.generic.j * algebraMap ℤ_[q] ℚ_[q] e.M.Δ =
      algebraMap ℤ_[q] ℚ_[q] e.M.c₄ ^ 3 := by
  rw [← map_Δ, ← map_c₄]
  change e.generic.j * e.generic.Δ = e.generic.c₄ ^ 3
  rw [j, ← coe_Δ', mul_right_comm, Units.inv_mul, one_mul]

lemma j_delta_norm :
    ‖e.generic.j‖ * ‖e.M.Δ‖ = ‖e.M.c₄‖ ^ 3 := by
  have := congrArg norm e.j_delta
  rw [norm_mul, norm_pow] at this
  exact this

lemma bounded_j (hd : IsUnit e.M.Δ) : ‖e.generic.j‖ ≤ 1 := by
  rw [← mul_one ‖e.generic.j‖, ← PadicInt.isUnit_iff.mp hd, e.j_delta_norm,
    PadicInt.isUnit_iff.mp hd]
  exact pow_le_one₀ (norm_nonneg _) e.M.c₄.prop

lemma delta_of_c4 (hj : ‖e.generic.j‖ ≤ 1) (hc : IsUnit e.M.c₄) :
    IsUnit e.M.Δ := by
  refine PadicInt.isUnit_iff.mpr (le_antisymm e.M.Δ.prop ?_)
  have h := mul_le_of_le_one_left (norm_nonneg e.M.Δ) hj
  rwa [e.j_delta_norm, PadicInt.isUnit_iff.mp hc, one_pow] at h

end Equation
end OAI.NumberTheory.Transcendence.Modularity.EC
