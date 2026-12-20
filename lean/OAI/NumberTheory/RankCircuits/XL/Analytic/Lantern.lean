module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.QExpansion

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic


open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups

/-- Summand defining `torch`. -/
def torchTerm (N : ℕ) (r s : ZMod N) (i j n : ℕ) (a : ℤ × ℤ) : ℂ :=
  if 0 < n ∧ a.1 * a.2 = n ∧ (a.1 : ZMod N) = r ∧ (a.2 : ZMod N) = s then
    (Int.sign a.1 : ℂ) * (a.1 : ℂ) ^ i * (a.2 : ℂ) ^ j
  else 0

/-- Two-index signed Lambert series. -/
def torch (N : ℕ) (r s : ZMod N) (i j : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => ∑ᶠ a, torchTerm N r s i j n a

/-- Analytic interface (proof obligation). -/
class Lantern : Prop where
  form (N : ℕ) [NeZero N] (r s : ZMod N) (hr : r ≠ 0) (hs : s ≠ 0) (i : ℕ) :
    ∃ f : ModularForm (Gamma1 (N^2)) ((i : ℤ)+1), qExpansion 1 f = torch N r s i 0
  seed (N : ℕ) [NeZero N] :
    ∃ H : ZMod N → ModularForm (Gamma1 N) 1,
      (∀ (a : ZMod N) (γ : SL(2, ℤ)), γ ∈ Gamma0 N →
        ((H a : ℍ → ℂ) ∣[(1 : ℤ)] γ) = (H ((γ.1 0 0 : ZMod N) * a) : ℍ → ℂ)) ∧
      ∀ (a : ZMod N) (n : ℕ), ∃ z : ℤ,
        2 * ((qExpansion 1 (H a)).coeff n - if n = 0 then (a.val : ℂ) else 0) = (N : ℂ) * z

variable (N : ℕ) (r s : ZMod N) (i j n : ℕ)

lemma coeff_torch :
    (torch N r s i j).coeff n = ∑ᶠ a, torchTerm N r s i j n a :=
  PowerSeries.coeff_mk _ _

lemma coeff_zero_torch : (torch N r s i j).coeff 0 = 0 := by
  simp [coeff_torch, torchTerm]

lemma finite_support_torchTerm : (Function.support (torchTerm N r s i j n)).Finite := by
  have he := Set.finite_Icc (-(n : ℤ)) n
  refine (he.prod he).subset fun a h => ?_
  rw [Function.mem_support, torchTerm] at h
  split at h
  · rename_i ha
    obtain ⟨hn, e, _⟩ := ha
    have bound (c : ℤ) (d : c ∣ n) : c ∈ Set.Icc (-(n : ℤ)) n := by
      have := Int.natAbs_le_of_dvd_ne_zero d (by omega)
      rw [Set.mem_Icc]; omega
    exact ⟨bound _ (e ▸ dvd_mul_right ..), bound _ (e ▸ dvd_mul_left ..)⟩
  · exact (h rfl).elim

lemma coeff_torch_succ :
    (torch N r s (i+1) (j+1)).coeff n = n * (torch N r s i j).coeff n := by
  rw [coeff_torch, coeff_torch, mul_finsum]
  refine finsum_congr fun a => ?_
  unfold torchTerm
  split
  · rename_i h
    have e : (n : ℂ) = (a.1 : ℂ) * a.2 := by exact_mod_cast h.2.1.symm
    rw [e, pow_succ, pow_succ]
    ring
  · rw [mul_zero]

lemma torch_swap : torch N r s i j = torch N s r j i := by
  ext n
  rw [coeff_torch, coeff_torch, ← finsum_comp_equiv (Equiv.prodComm ℤ ℤ)]
  refine finsum_congr fun a => ?_
  simp only [Equiv.prodComm_apply, torchTerm, Prod.fst_swap, Prod.snd_swap, mul_comm a.2,
    and_comm (a := (a.2 : ZMod N) = r)]
  split
  · rename_i h
    have hp : (0:ℤ) < a.1 * a.2 := h.2.1 ▸ Int.natCast_pos.mpr h.1
    have e : Int.sign a.1 = Int.sign a.2 := by
      rcases mul_pos_iff.mp hp with h|h
      · rw [Int.sign_eq_one_of_pos h.1, Int.sign_eq_one_of_pos h.2]
      · rw [Int.sign_eq_neg_one_of_neg h.1, Int.sign_eq_neg_one_of_neg h.2]
    rw [e, mul_right_comm]
  · rfl

end OAI.NumberTheory.RankCircuits.XL.Analytic
