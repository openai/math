module

public import OAI.NumberTheory.Transcendence.Tensor.Sensor.Game
public import OAI.NumberTheory.Transcendence.Arith.Adelic.Often

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor.Game

open Arith Emb MatrixApprox MvPolynomial

variable {L cost t t' r δ : ℝ} {p : Ports} {σ : Type} {K : Type} [Field K] [CharZero K]
  (G : Game L cost) (b : Option Nat.Primes) (κ : qbar →+* completedAt b)

/-- Transfer at a single underlying place. -/
theorem step_often {M : Gate p qbar} (H : Emb qbar → ℝ) (P : ℝ)
    (ht₀ : 0 ≤ t) (ht : t ≤ t') (ht₁ : t' ≤ 1)
    (hH : light H) (hH₀ : ∀ v, 0 ≤ H v) (hP₀ : 0 ≤ P)
    (hcost : cost * (L + mean qbar H) ≤ (t'-t) * (P*δ))
    (hheight : ∀ v : Emb qbar, MatSmall (H v) (M.map v.cHom))
    (hstep : Often δ fun g =>
      ∃ N : Gate p (completedAt b), G.defeated t' r N ∧
        MatSmall (-P) (M.map (κ.comp g.toRingHom) - N)) :
    G.defeated t r M := by
  obtain ⟨k, l, w, n, s⟩ := hstep.alloc b κ hP₀
  refine G.step H k ht₀ ht ht₁ hH l hH₀ n
    (hcost.trans (mul_le_mul_of_nonneg_left w (sub_nonneg.mpr ht))) hheight ?_
  intro v hv
  obtain ⟨e, g, hg, rfl⟩ := s v hv
  rw [e, cHom_galois]
  exact hg

theorem step_poly_often (A : Gate p (MvPolynomial σ qbar)) (H : Emb qbar → ℝ) (P : ℝ)
    (ht₀ : 0 ≤ t) (ht : t ≤ t') (ht₁ : t' ≤ 1)
    (hH : light H) (hH₀ : ∀ v, 0 ≤ H v) (hP₀ : 0 ≤ P)
    (hcost : cost * (L + mean qbar H) ≤ (t'-t) * (P*δ))
    (hheight : ∀ (v : Emb qbar) x, (∀ i, ‖x i‖ ≤ 1) →
       MatSmall (H v) (A.map (eval₂Hom v.cHom x)))
    (hstep : Often δ fun g => ∀ x, (∀ i, ‖x i‖ ≤ 1) →
       ∃ N : Gate p (completedAt b), G.defeated t' r N ∧
         MatSmall (-P) (A.map (eval₂Hom (κ.comp g.toRingHom) x) - N))
    (φ : qbar →+* K) (y : σ → K) :
    G.defeated (p := p) t r (A.map (eval₂Hom φ y)) := by
  obtain ⟨k, l, w, n, s⟩ := hstep.alloc b κ hP₀
  refine G.step_poly A H k ht₀ ht ht₁ hH l hH₀ n
    (hcost.trans (mul_le_mul_of_nonneg_left w (sub_nonneg.mpr ht))) hheight ?_ φ y
  intro v hv
  obtain ⟨e, g, hg, rfl⟩ := s v hv
  rw [e, cHom_galois]
  exact hg

/-- Polynomial transfer for any family natural over the ring of
parameters. Ring variables on the unit polydisc suffice as inputs
to the local tests, even if downstream use involves large parameters. -/
theorem step_natural_often
    (A : ∀ {R : Type} [CommRing R], (qbar →+* R) → (σ → R) → Gate p R)
    (nat : ∀ {R S : Type} [CommRing R] [CommRing S] (φ : qbar →+* R) (y : σ → R) (f : R →+* S),
      (A φ y).map f = A (f.comp φ) (f ∘ y))
    (H : Emb qbar → ℝ) (P : ℝ)
    (ht₀ : 0 ≤ t) (ht : t ≤ t') (ht₁ : t' ≤ 1)
    (hH : light H) (hH₀ : ∀ v, 0 ≤ H v) (hP₀ : 0 ≤ P)
    (hcost : cost * (L + mean qbar H) ≤ (t'-t) * (P*δ))
    (hheight : ∀ (v : Emb qbar) x, (∀ i, ‖x i‖ ≤ 1) →
       MatSmall (H v) (A v.cHom x))
    (hstep : Often δ fun g => ∀ x, (∀ i, ‖x i‖ ≤ 1) →
       ∃ N : Gate p (completedAt b), G.defeated t' r N ∧
         MatSmall (-P) (A (κ.comp g.toRingHom) x - N))
    (φ : qbar →+* K) (y : σ → K) :
    G.defeated t r (A φ y) := by
  have eval {R : Type} [CommRing R] (φ : qbar →+* R) (x : σ → R) :
      (A C X).map (eval₂Hom φ x) = A φ x := by
    rw [nat]
    congr 1
    · ext; simp
    · funext; simp
  rw [← eval]
  refine G.step_poly_often b κ _ H P ht₀ ht ht₁ hH hH₀ hP₀ hcost ?_ ?_ φ y
  · simp_rw [eval]; exact hheight
  · simp_rw [eval]; exact hstep

end OAI.NumberTheory.Transcendence.Tensor.Sensor.Game
