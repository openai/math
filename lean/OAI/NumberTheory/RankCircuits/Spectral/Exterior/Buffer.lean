module

public import OAI.NumberTheory.RankCircuits.Spectral.Exterior.Book
public import OAI.NumberTheory.RankCircuits.Spectral.Exterior.Packing

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral.Exterior

open EC Matrix

variable {ι X J : Type*} [Fintype ι] [Fintype J] {T : Theta}
    {D E : Matrix ι ι ℤ} {z w : ι → Z} {x : X → ι → Z}

open Filter

private theorem nonzero_rank [Finite X] (T : Theta) (x : X → ι → Z) (v : ι → ℤ) :
    ∃ z f, Sec T (vecMulVec v v) z f ∧ ∀ i, f (x i) ≠ 0 := by
  have h : ∀ᶠ a in generic, ∀ i, T.psi a (pair v (x i)) ≠ 0 := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [generic_ne (-pr (pair v (x i)))] with a ha
    rw [Ne, T.psi_eq_zero, add_comm, eq_neg_iff_add_eq_zero.symm]
    exact ha
  obtain ⟨a,n⟩ := h.exists
  exact ⟨_, _, (sec_pull v (T.sec_psi a)).adjust (one_smul _ _) rfl, n⟩

variable [DecidableEq ι]

theorem nonzero_gram [Finite X] (T : Theta) (x : X → ι → Z)
    (v : J → ι → ℤ) (d : ι → ℤ) (hd : ∀ i, 2 ≤ d i) (z : ι → Z) :
    ∃ f, Sec T (gram v + diagonal d) z f ∧ ∀ i, f (x i) ≠ 0 := by
  choose l g hg ng using fun j => nonzero_rank T x (v j)
  let w := z - ∑ j, l j
  choose f hf nf using fun a => exists_nonzero T (hd a) (w a) (fun i => x i a)
  have s : Sec T (gram v) (∑ j, l j) (∏ j, g j) :=
    Sec.prod (fun j _ => hg j)
  refine ⟨_, (s.mul (sec_diagonal hf)).adjust rfl (add_sub_cancel ..), fun i => ?_⟩
  rw [Pi.mul_apply, Finset.prod_apply, Finset.prod_apply]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => ng j i)
    (Finset.prod_ne_zero_iff.mpr fun a _ => nf a i)

def copies (L : ι → ℕ) (i : ι) := Fintype.card ι * (L i)^2 + 1

def buffer (L : ι → ℕ) : Matrix ι ι ℤ :=
  diagonal (fun i => 4 * copies L i)

variable (L : ι → ℕ)

private theorem buffer_eq :
    buffer L = diagonal (fun i => (padding L i : ℤ)) + diagonal (fun _ => 4) := by
  ext i j
  by_cases e : i = j
  · subst j
    simp [buffer, padding, copies]; ring
  · simp [buffer, e]

/-- Packing an error between two Gram matrices via diagonal buffer. -/
theorem absorb [Finite X] (sym : (E-D).IsSymm)
    (gap : ∀ i j, |(E-D) i j| ≤ (L i : ℤ) * L j) :
    Below (book T x ((2:ℤ) • D) z)
      (book T x ((2:ℤ) • E + buffer L) w) := by
  obtain ⟨v,hv⟩ := pack L _ sym gap
  obtain ⟨f,hf,n⟩ := nonzero_gram T x v (fun _ => 4) (fun _ => by decide) (w-z)
  refine book_mono (hf.adjust ?_ rfl) n
  rw [hv, smul_sub, buffer_eq]
  abel

/-- The buffer is deep enough to append any small direction. -/
theorem buffer_deep (u : ι → ℤ) (small : ∀ i, |u i| ≤ (L i : ℤ)) :
    Deep (buffer L) 2 u := by
  obtain ⟨v,hv⟩ := pack_neg L u small
  intro w hw
  rw [buffer_eq, ← hv, add_mulVec, add_dotProduct, add_mulVec, add_dotProduct,
    smul_mulVec, outer, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have i : 0 < (diagonal (fun _ => 4) *ᵥ w) ⬝ᵥ w := by
    obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra! h; exact hw (funext h)
    refine Finset.sum_pos' ?_ ⟨j, Finset.mem_univ j, ?_⟩
    · intro k _
      rw [mulVec_diagonal, mul_assoc, ← sq]; positivity
    · rw [mulVec_diagonal, mul_assoc, ← sq]; positivity
  linarith [gram_nonneg v w]

end OAI.NumberTheory.RankCircuits.Spectral.Exterior
