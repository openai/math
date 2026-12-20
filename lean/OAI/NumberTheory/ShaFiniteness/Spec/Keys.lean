module

public import OAI.NumberTheory.ShaFiniteness.Spec.Encoding
public import OAI.NumberTheory.ShaFiniteness.Spec.Cube

/-!
# The two sums for shifting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec


variable {u : Param}

def Job.shift (j : Job u) (ℓ : Bool) : u.Γ := if ℓ then j.τ else 0

namespace Encoding

variable (R : Encoding u) (j : Job u)

def hor (q : Fin u.d → u.Γ) (ℓ : Bool) : u.Index → u.Γ
  | none => j.shift ℓ
  | some k => (R.row k).c • q (R.row k).i

def ver (q : Fin u.d → u.Γ) : u.Index → u.Γ
  | none => ∑ i, j.edge i • q i
  | some k => (R.row k).c • q (R.row k).i + (R.row k).t

lemma keys {M : Type} (x : M → u.Box) (z : M → u.Γ) (b : M → Fin u.r) :
    ∃ β : u.Index → M → ℤ,
      (∀ i m, |β i m| ≤ u.r) ∧
      (∀ q ℓ m, horiz q (x m) + (if ℓ = true then (b m : ℕ) • j.τ else 0) =
        ∑ i, β i m • R.hor j q ℓ i) ∧
      (∀ q m, tag q j.edge (x m) (z m) (b m) = ∑ i, β i m • R.ver j q i) := by
  choose c hc hx hz using fun m => R.encodes (x m) (z m)
  refine ⟨fun i m => Option.elim i (b m) (c m), ?_, ?_, ?_⟩
  · rintro (_|k) m
    · change |(b m : ℤ)| ≤ _
      rw [abs_le]
      omega
    · exact hc m k
  · intro q ℓ m
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, hor, hx, Job.shift, natCast_zsmul]
    rw [apply_ite (_ • ·), smul_zero, add_comm]
  · intro q m
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, ver, smul_add, Finset.sum_add_distrib, hx, hz]
    simp only [tag, horiz, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    abel

end Encoding
end OAI.NumberTheory.ShaFiniteness.Spec
