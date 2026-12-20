module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Packet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


open scoped Matrix

section vectors

variable {A B : Type*} [CommRing A] [Field B]

/-- Pull back existence of a nonzero solution for homogeneous linear equations
in two unknowns. -/
lemma pull_vector (f : A →+* B) (hf : Function.Injective f)
    {I : Type*} (a b : I → A) {v : Fin 2 → B} (hv : v ≠ 0)
    (h : ∀ i, f (a i) * v 0 + f (b i) * v 1 = 0) :
    ∃ w : Fin 2 → A, w ≠ 0 ∧ ∀ i, a i * w 0 + b i * w 1 = 0 := by
  by_cases hz : ∀ i, a i = 0
  · refine ⟨![1,0], fun hw => ?_, fun i => by simp [hz]⟩
    have : (1 : A) = 0 := congrFun hw 0
    exact one_ne_zero (by simpa only [map_one, map_zero] using congrArg f this)
  push Not at hz
  rcases hz with ⟨i, hi⟩
  refine ⟨![-b i, a i], fun hw => hi (congrFun hw 1), fun j => ?_⟩
  apply hf
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_neg, map_zero]
  by_contra hn
  apply hv
  funext k
  rw [Pi.zero_apply]
  apply mul_left_cancel₀ hn
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · linear_combination f (b j) * h i - f (b i) * h j
  · linear_combination f (a i) * h j - f (a j) * h i

lemma base_vector (f : A →+* B) (hf : Function.Injective f)
    {I : Type*} (m : I → Mat A) :
    (∃ v : Fin 2 → B, v ≠ 0 ∧ ∀ i, f.mapMatrix (m i) *ᵥ v = v) ↔
    (∃ v : Fin 2 → A, v ≠ 0 ∧ ∀ i, m i *ᵥ v = v) := by
  constructor
  · rintro ⟨v, hv, e⟩
    let a (k : Fin 2) (j : I × Fin 2) := (m j.1 - 1) j.2 k
    have h (j : I × Fin 2) : f (a 0 j) * v 0 + f (a 1 j) * v 1 = 0 := by
      have h : f.mapMatrix (m j.1 - 1) *ᵥ v = 0 := by
        rw [map_sub, map_one, Matrix.sub_mulVec, Matrix.one_mulVec, e, sub_self]
      have hj := congrFun h j.2
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hj
      exact hj
    obtain ⟨w, hw, d⟩ := pull_vector f hf _ _ hv h
    refine ⟨w, hw, fun i => ?_⟩
    have : (m i - 1) *ᵥ w = 0 := by
      funext k
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact d (i,k)
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
  · rintro ⟨v, hv, e⟩
    refine ⟨f ∘ v, fun hz => hv (funext fun k => hf ?_), fun i => ?_⟩
    · rw [Pi.zero_apply, map_zero]
      exact congrFun hz k
    · funext k
      exact (f.map_mulVec _ _ _).symm.trans (congrArg (fun w => f (w k)) (e i))

end vectors

variable {p : Nat.Primes}

lemma ink_map_injective (p : Nat.Primes) :
    Function.Injective ((ink p).mapMatrix : Mat ℤ_[p] → Mat (QL p)) :=
  Matrix.map_injective (ink_injective p)

namespace GRep

variable (V : GRep p) {r : GRes p} (h : V.bar = r)

def dye : Lifting r where
  rho := (ink p).mapMatrix.toMonoidHom.comp V.rho
  continuous := V.continuous.matrix_map (ink_continuous p)
  det g := by rw [← V.det, RingHom.map_det]; rfl
  reduction g := by subst r; exact MatRed.ink_map (V.rho g)

lemma dye_rho (g : GQ) : (V.dye h).rho g = (ink p).mapMatrix (V.rho g) := rfl

lemma dye_solid : (V.dye h).Solid := fun _ _ _ => isInk_ink _

lemma dye_tr (g : GQ) : (V.dye h).tr g = ink p (V.tr g) := (map_mat_trace _ _).symm

lemma dye_rho_eq_one (g : GQ) : (V.dye h).rho g = 1 ↔ V.rho g = 1 :=
  map_eq_one_iff _ (ink_map_injective p)

lemma dye_ur (q : Nat.Primes) : ((V.dye h).here q).Ur ↔ V.Ur q := by
  simp only [Ur, Lifting.Ur, Lifting.here_rho, dye_rho_eq_one]

lemma dye_tame (q : Nat.Primes) : ((V.dye h).here q).Tame ↔ V.Tame q := by
  simp only [Tame, Lifting.Tame, Lifting.here_rho, dye_rho_eq_one]

lemma dye_finiteAt (q : Nat.Primes) : ((V.dye h).here q).FinIn ↔ V.FiniteAt q := by
  change (Set.range ((ink p).mapMatrix ∘ (fun g : inertia q => V.rho (loc q g)))).Finite ↔ _
  rw [Set.range_comp]
  exact Set.finite_image_iff (ink_map_injective p).injOn

lemma dye_hasInv (q : Nat.Primes) : ((V.dye h).here q).HasInv ↔ V.HasInv q := by
  simp only [HasInv, Lifting.HasInv, Lifting.here_rho, dye_rho]
  simpa only [Subtype.forall] using
    base_vector (ink p) (ink_injective p) (fun g : inertia q => V.rho (loc q g))

end GRep

end OAI.NumberTheory.RankCircuits.XL.Gal
