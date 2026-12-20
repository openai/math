module

public import OAI.RingTheory.LogValuation.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Length of an increasing chain of log valuations

Suppose each successive increase is witnessed on an element whose value never
changes again. Such elements are algebraically independent over the base field.
The proof adjoins them in order, using the Gauss formula for the polynomial
algebra at each step. This gives a lower bound on the transcendence degree
even after mapping the ring to another algebra, provided the last valuation
vanishes on the kernel of the map.
-/

namespace OAI.RingTheory.LogValuation

universe u v

open Polynomial

variable {K S : Type u} [Field K] [CommRing S] [Algebra K S]
variable {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private lemma horner {R : Type u} [Semiring R] {motive : R[X] → Prop} (p : R[X])
    (zero : motive 0) (step : ∀ P a, motive P → motive (X * P + C a)) : motive p := by
  induction p using (InvImage.wf degree wellFounded_lt).induction with
  | h p ih =>
    by_cases hp : p = 0
    · exact hp.symm ▸ zero
    rw [← p.X_mul_divX_add]
    exact step _ _ (ih _ (degree_divX_lt hp))

/-- Horner step: if the constant term has the same valuation at two points,
and the value of the variable increased strictly, then there can be no cancellation against
a multiple of the variable at the second point. -/
private lemma horner_gauss {v w : LogValuation S Γ} (h : v ≤ w) {x a : S}
    (hx : v x < w x) (ha : v a = w a) (b : S) :
    w (x * b + a) = max (w x + w b) (w a) := by
  rw [← w.map_mul]
  apply le_antisymm (w.map_add _ _)
  by_cases e : w (x * b) = w a
  · rw [e, max_self]
    by_cases hb : w b = ⊥
    · rw [← e, w.map_mul, hb, WithBot.add_bot]
      exact bot_le
    have hlt : v (x * b) < v a := by
      rw [ha, ← e, w.map_mul, v.map_mul]
      exact lt_of_le_of_lt (add_le_add le_rfl (h _)) (WithBot.add_lt_add_right hb hx)
    rw [← ha, ← v.map_add_eq_of_lt_right hlt]
    exact h _
  · exact (w.map_add_of_distinct_val e).ge

private lemma stable_polynomial {v w z : LogValuation S Γ} (hvw : v ≤ w) (hwz : w ≤ z)
    {x : S} (hx : v x < w x) (hxz : w x = z x)
    {R : Type u} [CommRing R] [Algebra K R] (f : R →ₐ[K] S)
    (h : ∀ a, v (f a) = z (f a) ∧ (z (f a) = ⊥ → a = 0))
    (p : R[X]) :
    w (aevalTower f x p) = z (aevalTower f x p) ∧ (z (aevalTower f x p) = ⊥ → p = 0) := by
  have hx' : v x < z x := hx.trans_eq hxz
  induction p using horner with
  | zero => simp
  | step p a ih =>
    have ha : v (f a) = w (f a) :=
      le_antisymm (hvw _) ((hwz _).trans (h a).1.ge)
    rw [map_add, map_mul, aevalTower_X, aevalTower_C, horner_gauss hvw hx ha,
      horner_gauss (hvw.trans hwz) hx' (h a).1, hxz, ih.1, ← ha, (h a).1]
    refine ⟨rfl, fun hbot => ?_⟩
    obtain ⟨hs, ha⟩ := max_eq_bot.mp hbot
    have hp := (WithBot.add_eq_bot.mp hs).resolve_left (ne_bot_of_gt hx')
    simp [ih.2 hp, (h a).2 ha]

private lemma field_stable {v z : LogValuation K Γ} (h : v ≤ z) (a : K) :
    v a = z a ∧ (z a = ⊥ → a = 0) := by
  refine ⟨?_, z.eq_bot_iff.mp⟩
  by_cases ha : a = 0
  · simp [ha]
  refine le_antisymm (h _) ((WithBot.add_le_add_iff_right (v.ne_bot (inv_ne_zero ha))).mp ?_)
  calc
    _ ≤ z a + z a⁻¹ := add_le_add le_rfl (h _)
    _ = _ := by rw [← z.map_mul, ← v.map_mul, mul_inv_cancel₀ ha, v.map_one, z.map_one]

/-- A chain with persistent witnesses of strict increase has length at most
the transcendence degree of `R` if the last valuation sends the kernel
of `ψ` to `⊥`. -/
public theorem chain_length_le_trdeg {R : Type u} [CommRing R] [Algebra K R]
    (n : ℕ) (ν : ℕ → LogValuation S Γ)
    (hν : ∀ i < n, ν i ≤ ν (i + 1))
    (hstep : ∀ i < n, ∃ t, ν i t < ν (i + 1) t ∧ ν (i + 1) t = ν n t)
    (ψ : S →ₐ[K] R) (hψ : ∀ t, ψ t = 0 → ν n t = ⊥) :
    (n : Cardinal) ≤ Algebra.trdeg K R := by
  have hle (i : ℕ) (hi : i ≤ n) : ν i ≤ ν n := by
    induction hi using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih => exact (hν i hi).trans ih
  -- After i steps we have already accumulated i variables,
  -- stably through to the final valuation.
  have grow (i : ℕ) (hi : i ≤ n) :
      ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra K A)
        (f : A →ₐ[K] S), Algebra.trdeg K A = i ∧
        ∀ a, ν i (f a) = ν n (f a) ∧ (ν n (f a) = ⊥ → a = 0) := by
    induction i with
    | zero =>
      exact ⟨K, _, inferInstance, _, Algebra.ofId K S, by rw [trdeg_eq_zero, Nat.cast_zero],
        field_stable (LogValuation.comap_mono (algebraMap K S) (hle 0 hi))⟩
    | succ i ih =>
      obtain ⟨A, _, _, _, f, htd, hf⟩ := ih (by omega)
      obtain ⟨x, hx, hx'⟩ := hstep i hi
      refine ⟨A[X], _, inferInstance, _, aevalTower f x, ?_,
        stable_polynomial (hν i hi) (hle _ hi) hx hx' f hf⟩
      rw [← trdeg_add_eq K A, trdeg_of_isDomain, htd, Nat.cast_succ]
  obtain ⟨A, _, _, _, f, htd, hf⟩ := grow n le_rfl
  rw [← htd]
  exact trdeg_le_of_injective (ψ.comp f)
    ((injective_iff_map_eq_zero _).mpr fun a ha => (hf a).2 (hψ _ ha))

end OAI.RingTheory.LogValuation
