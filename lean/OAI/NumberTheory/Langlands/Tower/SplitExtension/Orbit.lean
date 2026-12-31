module

public import OAI.NumberTheory.Langlands.Tower.SplitExtension

/-!
# The orbit polynomial

Descend via the monic polynomial whose roots are the deck-translates of a function.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tower.SplitExtension

open Polynomial

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem orbitPolynomial (h : SplitExtension A B) (b : B) :
    ∃ p : A[X], p.Monic ∧ ∀ {K : Type} [Field K] [IsAlgClosed K] (x : A →+* K) (c : K),
      (p.map x).eval c = 0 ↔
        ∃ y : B →+* K, (∀ a, y (algebraMap A B a) = x a) ∧ y b = c := by
  let s := (h.orbit b).toFinset
  have mem (t) : t ∈ s ↔ ∃ g : B ≃ₐ[A] B, g b = t := Set.Finite.mem_toFinset _
  have perm (g : B ≃ₐ[A] B) (t : B) (ht : t ∈ s) : g t ∈ s := by
    obtain ⟨u, rfl⟩ := (mem t).mp ht
    exact (mem _).mpr ⟨u.trans g, rfl⟩
  let q := ∏ t ∈ s, (X - C t)
  have lift : q ∈ lifts (algebraMap A B) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    apply h.invariant
    intro g
    have eq : q.map g.toAlgHom.toRingHom = q := by
      simp only [q, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
      refine Finset.prod_bij (fun t _ => g t) (perm g)
        (fun _ _ _ _ he => g.injective he) ?_ (fun _ _ => rfl)
      exact fun t ht => ⟨g.symm t, perm _ _ ht, g.apply_symm_apply t⟩
    exact (coeff_map ..).symm.trans (congrArg (·.coeff n) eq)
  obtain ⟨p, hp⟩ := (mem_lifts _).mp lift
  refine ⟨p, h.faithful.monic_map_iff.mpr ?_, ?_⟩
  · rw [hp]
    exact monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  intro K _ _ x c
  have roots (y : B →+* K) (hy : ∀ a, y (algebraMap A B a) = x a) :
      (p.map x).eval c = 0 ↔ ∃ t ∈ s, y t = c := by
    have e : y.comp (algebraMap A B) = x := RingHom.ext hy
    rw [← e, ← map_map, hp]
    simp only [q, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eval_prod, eval_sub,
      eval_X, eval_C, Finset.prod_eq_zero_iff, sub_eq_zero]
    exact exists_congr (fun _ => and_congr_right (fun _ => eq_comm))
  constructor
  · intro hc
    have := h.integral
    obtain ⟨y, hy⟩ := lift_integral_point h.faithful x
    obtain ⟨t, ht, eq⟩ := (roots y hy).mp hc
    obtain ⟨g, rfl⟩ := (mem t).mp ht
    exact ⟨y.comp g.toAlgHom.toRingHom, fun a => (congrArg y (g.commutes a)).trans (hy a), eq⟩
  · rintro ⟨y, hy, hc⟩
    exact (roots y hy).mpr ⟨b, (mem _).mpr ⟨.refl, rfl⟩, hc⟩

end OAI.NumberTheory.Langlands.Tower.SplitExtension
