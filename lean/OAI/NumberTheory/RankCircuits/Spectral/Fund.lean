module

public import OAI.NumberTheory.RankCircuits.Spectral.Monomials
public import OAI.NumberTheory.RankCircuits.Spectral.Descend

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

variable {K S I D N : Type*} [Field K]
    [Fintype S] [Fintype I] [Fintype D] [Fintype N]

/-- Buy the cards `u` from two books `d` and `n`
(denominator and numerator, respectively). -/
def ReadsWith (φ : K →+* ℂ)
    (u : I → S → K) (d : D → S → K) (n : N → S → K) : Prop :=
  ∃ k : S → ℂ, (∀ p, k p ≠ 0) ∧
    k ∈ cards (fun r => φ ∘ d r) ∧ ∀ i, k * (φ ∘ u i) ∈ cards (fun j => φ ∘ n j)

variable {φ : K →+* ℂ} {u : I → S → K} {d : D → S → K} {n : N → S → K}

omit [Fintype S] [Fintype I] [Fintype D] in
theorem ReadsWith.of_below (h₀ : 1 ∈ cards (fun i => φ ∘ u i))
    (h : Below (cards (fun i => φ ∘ u i)) (cards (fun r => φ ∘ d r))) :
    ReadsWith φ u d d := by
  obtain ⟨k, hk, h⟩ := h
  exact ⟨k, hk, by simpa using h 1 h₀, fun i => h _ (mem_cards _ i)⟩

theorem ReadsWith.descend [NumberField K]
    (h : ReadsWith φ u d n) {H : ℝ} (hH : 1 ≤ H)
    (hS : Real.log (Fintype.card S) ≤ H)
    (hu : ∀ i p, ht (u i p) ≤ H)
    (hd : ∀ r p, ht (d r p) ≤ H)
    (hn : ∀ j p, ht (n j p) ≤ H) :
    let bill := ((Fintype.card D:ℝ) + Fintype.card I * Fintype.card N)^2 * (4*H)
    ∃ (a : D → K) (b : I → N → K),
      (∀ p, ∑ r, a r * d r p ≠ 0) ∧
      (∀ i p, (∑ r, a r * d r p) * u i p = ∑ j, b i j * n j p) ∧
      (∀ r, ht (a r) ≤ bill) ∧ (∀ i j, ht (b i j) ≤ bill) := by
  classical
  obtain ⟨k, hk, hk', hk''⟩ := h
  obtain ⟨a, ha⟩ := mem_cards_iff.mp hk'
  choose b hb using fun i => mem_cards_iff.mp (hk'' i)
  let x := Sum.elim a (Function.uncurry b)
  let A : I × S → D ⊕ (I × N) → K := fun (i,p) =>
    Sum.elim (fun r => d r p * u i p) (fun (i',j) => if i'=i then -(n j p) else 0)
  let W : S → D ⊕ (I × N) → K := fun p =>
    Sum.elim (fun r => d r p) (fun _ => 0)
  refine Exists.elim (Spectral.descend φ A W (H:=2*H) (by linarith) ?_ x ?_ ?_) ?_
  rotate_left 3
  · rintro y ⟨hz, hne, hty⟩ bill
    have bound c : ht (y c) ≤ bill := by
      apply (hty c).trans
      simp only [bill, Fintype.card_sum, Fintype.card_prod, Nat.cast_add, Nat.cast_mul]
      gcongr
      linarith
    refine ⟨fun r => y (.inl r), fun i j => y (.inr (i,j)), ?_, ?_,
      fun _ => bound _, fun _ _ => bound _⟩
    · intro p
      specialize hne p
      rw [dotProduct_comm] at hne
      simpa [W, dotProduct, Fintype.sum_sum_type] using hne
    · intro i p
      specialize hz (i,p)
      rw [dotProduct_comm] at hz
      rw [← sub_eq_zero]
      simpa [A, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        ← mul_assoc, ← Finset.sum_mul, apply_ite, sub_eq_add_neg] using hz
  · rintro ⟨i,p⟩ (r|⟨i',j⟩)
    · exact (ht_mul_le _ _).trans (by linarith [hd r p, hu i p])
    · change ht (if _ then _ else _) ≤ _
      split
      · rw [ht_neg]
        linarith [hn j p]
      · rw [ht_zero]
        linarith
  · rintro ⟨i,p⟩
    specialize hb i p
    rw [dotProduct_comm]
    rw [Pi.mul_apply, ha p, ← sub_eq_zero] at hb
    simpa [A, x, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      ← mul_assoc, ← Finset.sum_mul, apply_ite, sub_eq_add_neg, Finset.sum_comm (f := fun x y ↦ if x = i then -(b x y * φ (n y p)) else 0)] using hb
  · intro p
    specialize hk p
    rw [dotProduct_comm]
    rw [ha p] at hk
    simpa [W, x, dotProduct, Fintype.sum_sum_type] using hk

end OAI.NumberTheory.RankCircuits.Spectral
