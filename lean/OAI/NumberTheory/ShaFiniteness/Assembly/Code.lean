module

public import OAI.NumberTheory.ShaFiniteness.Assembly.Trial

/-!
# Place values encoding group elements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

/-- A bijective encoding of Γ by a block of k digits. -/
structure Code (u : Param) (k : ℕ) where
  τ : Fin k → u.Γ
  encode : (Fin k → Fin u.r) ≃ u.Γ
  eq (b) : encode b = ∑ i, ((b i : Fin u.r) : ℕ) • τ i

variable {u : Param} {n k : ℕ}

private theorem place_values (u : Param) {m : ℕ} (h : u.D = u.r ^ m) :
    Nonempty (Code u (m+m)) := by
  let p (i : Fin m) : ZMod u.D := (u.r : ZMod u.D) ^ i.val
  let e₀ : Fin u.D ≃ ZMod u.D :=
    ⟨fun i => (i.val : ZMod u.D), fun z => ⟨z.val, z.val_lt⟩,
      fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt), ZMod.natCast_zmod_val⟩
  let e : (Fin m → Fin u.r) ≃ ZMod u.D :=
    finFunctionFinEquiv.trans ((finCongr h.symm).trans e₀)
  have e_apply (b) : e b = ∑ i, ((b i : Fin u.r) : ℕ) • p i := by
    change ((finFunctionFinEquiv b).val : ZMod u.D) = _
    rw [finFunctionFinEquiv_apply]
    simp [p, nsmul_eq_mul]

  refine ⟨⟨Fin.addCases (fun i => (p i, 0)) (fun i => (0, p i)),
    (Fin.appendEquiv m m).symm.trans (Equiv.prodCongr e e), fun b => ?_⟩⟩
  rw [Fin.sum_univ_add, Equiv.trans_apply, Fin.appendEquiv_symm_apply]
  simp_rw [Fin.addCases_left, Fin.addCases_right]
  apply Prod.ext <;> simp [e_apply, Prod.fst_sum, Prod.snd_sum]

theorem exists_dimensions_code (u : Param) :
    ∃ n k, Dimensions n k ∧ Nonempty (Code u k) :=
  ⟨10 ^ 100, _, ⟨by norm_num, by norm_num [Param.B]⟩, place_values u u.D_eq⟩

namespace Code
variable (c : Code u k)

def partialSum (t : Fin (k+1)) (b : Fin k → Fin u.r) : u.Γ :=
  ∑ i, if i.castSucc < t then (b i).val • c.τ i else 0

@[simp] theorem partialSum_zero (b) : c.partialSum 0 b = 0 := by
  simp [partialSum]

@[simp] theorem partialSum_last (b) : c.partialSum (Fin.last k) b = c.encode b := by
  simp [partialSum, c.eq]


theorem partialSum_succ (j : Fin k) (b) :
    c.partialSum j.succ b = c.partialSum j.castSucc b + (b j).val • c.τ j := by
  rw [← sub_eq_iff_eq_add', partialSum, partialSum, ← Finset.sum_sub_distrib,
    Fintype.sum_eq_single j]
  · simp
  · intro i h
    have hj : i.castSucc < j.succ ↔ i.castSucc < j.castSucc := by
      have hn : i.val ≠ j.val := fun e => h (Fin.ext e)
      change i.val < j.val+1 ↔ i.val < j.val
      omega
    simp only [hj, sub_self]

end Code
end Assembly
end OAI.NumberTheory.ShaFiniteness
