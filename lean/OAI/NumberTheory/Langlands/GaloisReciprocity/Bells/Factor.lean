module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bells.Canon
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bells.Clang
import OAI.NumberTheory.Langlands.ArchFactors

/-! # Archimedean L-factor log derivative -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bells

open Probe

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

open Complex

/-- Archimedean factor with shifts as in P6. -/
def factor (m : Multiset ℂ) (z : ℂ) := (m.map (fun r => Gammaℝ (z+r))).prod

private lemma factor_log (m : Multiset ℂ) (t : ℝ) (hm : ∀ r ∈ m, 0 ≤ r.re) :
    ∃ z, LogAt (factor m) (1/2 + t*I) z ∧
      z.re = tally m (fun r => psi (r + t * I)) := by
  induction m using Multiset.induction with
  | empty =>
    simp [tally]
    exact ⟨0, LogAt.const _ one_ne_zero, rfl⟩
  | @cons r m ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hm
    obtain ⟨z,hz,h⟩ := ih hm.2
    rw [show factor (r ::ₘ m) = fun w => Gammaℝ (w+r) * factor m w by ext; simp [factor]]
    have p : 0 < (1/2 + t*I + r).re := by
      simpa using add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ)<1/2) hm.1
    refine ⟨_, (LogAt.translate r (LogAt.gammaReal p)).mul hz, ?_⟩
    rw [add_re,h,show 1/2 + t*I + r = 1/2 + (r + t*I) by ring]
    simp [tally,psi]

theorem T_log {P : Param (LocalWeil K)} (hp : P.Unitary) (t : ℝ) :
    let z := 1/2 + t*I
    DifferentiableAt ℂ (factor P.shifts) z ∧ factor P.shifts z ≠ 0 ∧
      T P t = (logDeriv (factor P.shifts) z).re / P.dim := by
  obtain ⟨z, hz, h⟩ := factor_log P.shifts t (fun _ => hp.shifts_re_nonneg)
  refine ⟨hz.diff, hz.ne, ?_⟩
  rw [hz.eq,h]
  rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bells

