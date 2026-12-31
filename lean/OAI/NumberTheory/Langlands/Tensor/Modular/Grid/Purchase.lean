module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Grid.Defs

/-!
# Combining budgets and products for palette witnesses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Modular.Grid

variable {K : Type} [Field K]

variable {α : Type}

/-- Exact, unrestricted coefficients. -/
def Paid (P : Set (α → K)) (t : α → K) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (v : ι → α → K) (z : ι → K),
    (∀ i, v i ∈ P) ∧ Fits ι r ∧ ∀ a, t a = ∑ i, z i * v i a

variable {P : Set (α → K)} {t : α → K} {r b d : ℝ}

theorem Paid.mono {s : ℝ} (h : Paid P t r) (le : r ≤ s) : Paid P t s := by
  obtain ⟨ι, _, v, z, hv, hs, he⟩ := h
  exact ⟨ι, inferInstance, v, z, hv, hs.mono le, he⟩

theorem Paid.smul (h : Paid P t r) (c : K) : Paid P (c • t) r := by
  obtain ⟨ι, _, v, z, hv, hs, he⟩ := h
  refine ⟨ι, inferInstance, v, fun i => c * z i, hv, hs, fun a => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, he, Finset.mul_sum]
  simp only [mul_assoc]

theorem Paid.one (h : t ∈ P) : Paid P t 0 := by
  exact ⟨Unit, inferInstance, fun _ => t, fun _ => 1,
    fun _ => h, .subsingleton, fun a => by simp⟩

theorem Make.error (h : ∀ a, Error (t a) d) : Make P t b r d :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim,
    fun i => i.elim, fun i => i.elim, .empty, by simpa⟩

section

variable [CharZero K]

theorem Make.mono {b' r' d' : ℝ} (h : Make P t b r d)
    (hb : b ≤ b') (hr : r ≤ r') (hd : d ≤ d') : Make P t b' r' d' := by
  obtain ⟨ι, _, v, z, hv, hz, hs, he⟩ := h
  exact ⟨ι, inferInstance, v, z, hv, fun i => (hz i).mono hb,
    hs.mono hr, fun a => (he a).mono hd⟩

theorem Paid.make {e : ℝ} (h : Paid P t r)
    (bits : ∀ v ∈ P, ∀ a, Bits (v a) e)
    (reduce : ∀ x : K, ∃ y, Bits y b ∧ Error (x-y) d) :
    Make P t b r (r+(d+e)) := by
  obtain ⟨ι, _, v, z, hv, hs, he⟩ := h
  choose y hy hd using fun i => reduce (z i)
  refine ⟨ι, inferInstance, v, y, hv, hy, hs, fun a => ?_⟩
  rw [he, ← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  apply Error.sum_const (fun i _ => (hd i).mul (bits _ (hv i) a))
  simpa using fits_iff.mp hs

theorem Make.sum {ι : Type} [Fintype ι] {f : ι → α → K} {c : ℝ}
    (h : ∀ i, Make P (f i) b r d) (size : Fits ι c) :
    Make P (∑ i, f i) b (c+r) (c+d) := by
  choose J _ v z hv hz hs he using h
  refine ⟨Sigma J, inferInstance, fun i => v i.1 i.2, fun i => z i.1 i.2,
    fun i => hv .., fun i => hz .., size.sigma hs, fun a => ?_⟩
  rw [Fintype.sum_sigma, Finset.sum_apply, ← Finset.sum_sub_distrib]
  exact Error.sum_const (fun i _ => he i a) (by simpa using fits_iff.mp size)

end

section

variable {ι : Type} [Fintype ι] {γ : ι → Type}

/-- Distributivity for linear representations. -/
theorem expand {J : ι → Type} [∀ i, Fintype (J i)] [DecidableEq ι]
    {f : ∀ i, γ i → K} (v : ∀ i, J i → γ i → K) (z : ∀ i, J i → K)
    (h : ∀ i a, f i a = ∑ j, z i j * v i j a) (a) :
    tpi f a = ∑ j : ∀ i, J i, (∏ i, z i (j i)) * tpi (fun i => v i (j i)) a := by
  simp only [tpi, finprod_eq_prod_of_fintype, h]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

theorem fits_pi [∀ i, Fintype (γ i)] {m : ι → ℝ}
    (h : ∀ i, Fits (γ i) (m i)) : Fits (∀ i, γ i) (∑ i, m i) := by
  classical
  rw [fits_iff, Fintype.card_pi, Nat.cast_prod, Real.rpow_sum_of_pos (by norm_num)]
  exact Finset.prod_le_prod₀ (by intros; positivity) (fun i _ => fits_iff.mp (h i))

theorem Paid.grid {p : ∀ i, Set (γ i → K)} {f : ∀ i, γ i → K} {m : ι → ℝ}
    (h : ∀ i, Paid (p i) (f i) (m i)) :
    Paid (grid p) (tpi f) (∑ i, m i) := by
  classical
  choose J _ v z hv hs he using h
  exact ⟨∀ i, J i, inferInstance, fun j => tpi fun i => v i (j i),
    fun j => ∏ i, z i (j i),
    fun j => ⟨_, fun i => hv i (j i), rfl⟩, fits_pi hs, expand v z he⟩

end

end OAI.NumberTheory.Langlands.Tensor.Modular.Grid
