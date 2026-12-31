module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Rank

/-!
# Reindexing arrays for relative rank
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Modular

variable {X K α β γ δ : Type}

/-- One array as reindexing of another. We only need the locality
implication for reading gates of the second array on the first. -/
def Reindex (A : Format X α) (t : α → K) (C : Format X γ) (v : γ → K) : Prop :=
  ∃ e : α ≃ γ, (∀ x i j, A.eqAt x i j → C.eqAt x (e i) (e j)) ∧ ∀ i, v (e i) = t i

variable [Field K] {A : Format X α} {B : Format X β} {C : Format X γ} {D : Format X δ}
  {t : α → K} {u : β → K} {v : γ → K} {w : δ → K} {d r : ℝ}

theorem Rank.reindex [Finite β] (h : Rank C v D w r)
    (p : Reindex A t C v) (q : Reindex B u D w) :
    Rank A t B u r := by
  obtain ⟨e, he, ht⟩ := p
  obtain ⟨f, hf, hu⟩ := q
  obtain ⟨ι, _, g, z, hr, hg, rfl⟩ := h
  let k (i) : Gates B A K :=
    ⟨fun x a b => g i x (e a) (f b),
     fun _ _ _ _ _ ha hb => (g i).respects (he _ _ _ ha) (hf _ _ _ hb)⟩
  refine ⟨ι, inferInstance, k, z, hr, fun i x a b => hg i _ _ _, ?_⟩
  let := Fintype.ofFinite β
  let := Fintype.ofEquiv β f
  have eq (i a) : (k i).apply u a = (g i).apply w (e a) := by
    simp only [Gates.apply, finsum_eq_sum_of_fintype]
    exact (Fintype.sum_equiv f _ _ (fun b => by rw [hu]; rfl))
  funext a
  rw [← ht]
  simp only [Finset.sum_apply, Pi.smul_apply, eq]

theorem SoftRank.reindex [Finite β] (h : SoftRank C v D w d r)
    (p : Reindex A t C v) (q : Reindex B u D w) :
    SoftRank A t B u d r := by
  obtain ⟨e, he, ht⟩ := p
  obtain ⟨v', hr, hd⟩ := h
  exact ⟨v' ∘ e, hr.reindex ⟨e, he, fun _ => rfl⟩ q, fun i => by rw [← ht]; exact hd _⟩

namespace Reindex

omit [Field K] in
theorem refl : Reindex A t A t := ⟨.refl _, fun _ _ _ => id, fun _ => rfl⟩

theorem smul (h : Reindex A t C v) (z : K) : Reindex A (z • t) C (z • v) := by
  obtain ⟨e, he, ht⟩ := h
  exact ⟨e, he, fun _ => by simp [ht]⟩

variable {l m n : ℕ}

theorem split (e : Fin l ⊕ Fin m ≃ Fin n) (A : Format X α)
    (f : Fin n → α → K) :
    Reindex (A.pow n) (tpi f) ((A.pow l).prod (A.pow m))
      (outer (tpi (fun i => f (e (.inl i)))) (tpi (fun j => f (e (.inr j))))) := by
  refine ⟨(Equiv.arrowCongr e.symm (.refl _)).trans (Equiv.sumArrowEquivProdArrow ..),
    fun _ _ _ h => ⟨fun i => h (e (.inl i)), fun j => h (e (.inr j))⟩, fun a => ?_⟩
  simp only [outer, tpi, finprod_eq_prod_of_fintype]
  rw [← e.prod_comp (fun i => f i (a i)), Fintype.prod_sum_type]
  rfl

theorem split_pow (e : Fin l ⊕ Fin m ≃ Fin n) (A : Format X α)
    (t : α → K) :
    Reindex (A.pow n) (tpow t n) ((A.pow l).prod (A.pow m)) (outer (tpow t l) (tpow t m)) :=
  split e A (fun _ => t)

theorem add (A : Format X α) (t : α → K) (l m : ℕ) :
    Reindex (A.pow (l+m)) (tpow t (l+m)) ((A.pow l).prod (A.pow m))
      (outer (tpow t l) (tpow t m)) :=
  split_pow finSumFinEquiv A t

theorem mul (A : Format X α) (t : α → K) (m n : ℕ) :
    Reindex (A.pow (m*n)) (tpow t (m*n)) ((A.pow n).pow m) (tpow (tpow t n) m) := by
  let e : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
  refine ⟨(Equiv.arrowCongr e.symm (.refl _)).trans (Equiv.curry ..),
    fun _ _ _ h i j => h (e (i, j)), fun a => ?_⟩
  simp only [tpow, tpi, finprod_eq_prod_of_fintype]
  rw [← e.prod_comp (fun i => t (a i)), Fintype.prod_prod_type]
  rfl

theorem interchange (A : Format X α) (t : α → K)
    (B : Format X β) (u : β → K) (n : ℕ) :
    Reindex ((A.pow n).prod (B.pow n)) (outer (tpow t n) (tpow u n))
      ((A.prod B).pow n) (tpow (outer t u) n) := by
  refine ⟨(Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => α) (fun _ => β)).symm,
    fun _ _ _ h i => ⟨h.1 i, h.2 i⟩, fun a => ?_⟩
  simp only [tpow, tpi, outer, finprod_eq_prod_of_fintype, Finset.prod_mul_distrib]
  rfl

end Reindex

theorem tpow_ne_zero (h : t ≠ 0) (n : ℕ) : tpow t n ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp h
  apply Function.ne_iff.mpr
  exact ⟨fun _ => a, by
    simp [tpow, tpi, finprod_eq_prod_of_fintype, pow_ne_zero n (show t a ≠ 0 from ha)]⟩

theorem tpi_sum {n : ℕ} {ι : Type} [Fintype ι] (f : Fin n → ι → α → K) :
    tpi (fun i => ∑ j, f i j) = ∑ d : Fin n → ι, tpi (fun i => f i (d i)) := by
  funext a
  simp only [Finset.sum_apply, tpi, finprod_eq_prod_of_fintype, Fintype.prod_sum]

theorem tpi_smul {n : ℕ} (c : Fin n → K) (f : Fin n → α → K) :
    tpi (fun i => c i • f i) = (∏ i, c i) • tpi f := by
  funext a
  simp only [Pi.smul_apply, tpi, finprod_eq_prod_of_fintype, smul_eq_mul,
    Finset.prod_mul_distrib]

end OAI.NumberTheory.Langlands.Tensor.Modular
