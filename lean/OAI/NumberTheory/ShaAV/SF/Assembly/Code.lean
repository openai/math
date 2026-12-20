module

public import OAI.NumberTheory.ShaAV.SF.Assembly.Trial

/- Modified from ShaFiniteness.Assembly.Code; see also credits in ShaFiniteness. -/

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
structure CodeV (u : ParamV) (k : ℕ) where
  τ : Fin k → u.Γ
  encode : (Fin k → Fin u.r) ≃ u.Γ
  eq (b) : encode b = ∑ i, ((b i : Fin u.r) : ℕ) • τ i

variable {u : ParamV} {n k : ℕ}

private theorem place_valuesV (u : ParamV) {m : ℕ} (h : u.D = u.r ^ m) :
    Nonempty (CodeV u (m * (2 * u.dim))) := by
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

  let f : Fin (2 * u.dim) × Fin m ≃ Fin (m * (2 * u.dim)) :=
    (Equiv.prodComm _ _).trans finProdFinEquiv
  let value (i : Fin (2 * u.dim) × Fin m) : u.Γ :=
    fun j => if i.1 = j then p i.2 else 0
  refine ⟨⟨value ∘ f.symm,
    ((Equiv.arrowCongr f.symm (Equiv.refl _)).trans (Equiv.curry ..)).trans
      (Equiv.piCongrRight fun _ => e), fun b => ?_⟩⟩
  rw [← Equiv.sum_comp f, Fintype.sum_prod_type]
  funext j
  change e (fun i => b (f (j, i))) = _
  simp [e_apply, value, Finset.sum_apply]

theorem exists_dimensions_codeV (u : ParamV) :
    ∃ n k, DimensionsV u n k ∧ Nonempty (CodeV u k) :=
  ⟨u.Y ^ 40, u.steps, ⟨Nat.cast_pow .., rfl⟩, place_valuesV u u.D_eq⟩

namespace CodeV
variable (c : CodeV u k)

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

end CodeV
end Assembly
end OAI.NumberTheory.ShaFiniteness
