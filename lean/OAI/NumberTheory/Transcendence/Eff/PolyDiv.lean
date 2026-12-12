module

public import OAI.NumberTheory.Transcendence.Eff.Polynomial
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Effective polynomial division

* Division by monic. Works even with semidecidable equality if monicity
  is known (`can_divRem_monic`).
* Division and gcd over fields with decidable equality. Euclidean
  operations also for general Euclidean domains.
* Roots of split polynomials.
* Decide irreducibility using a splitting field.
* Compute minpoly over a field with irreducibility testing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

namespace Poly

open Polynomial

local macro "POLYR " r:ident ", " b:term : term =>
  `(ALL ($r:ident : Type*) [Ring $r] [ERep $r], ringOps $r ⟶ₑ $b)

private theorem can_divRemAt_aux :
    Can (POLYR R, INPUT (g : R[X]) (d : ℕ), ALL _ : g.natDegree ≤ d ∧ g.coeff d = 1,
      INPUT (k : ℕ) (p : R[X]), ALL _ : p.degree < (↑(d + k) : WithBot ℕ),
      FIND qr : R[X] × R[X],
        qr.2 + g * qr.1 = p ∧ qr.2.degree < d) := by
  eff_intro' R g d hg
  eff_rec ih on k => k
  eff_destruct! k with [] [k]
  · eff_intro p hp
    eff_use (0,p)
    · eff
    · simpa using hp
  eff_intro p hp
  let t := monomial k (p.coeff (d + k))
  have bd : (p - g * t).degree < (↑(d + k) : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero] at hp ⊢
    intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [show d + k + j = d + j + k by omega, coeff_sub, coeff_mul_monomial]
    cases j with
    | zero => simp [hg.2]
    | succ j =>
      rw [hp _ (by omega), coeff_eq_zero_of_natDegree_lt (p := g) (by omega)]
      simp
  eff_obtain qr h := ih k (Nat.lt_succ_self k) (p - g * t) bd
  · eff
  · eff
  eff_use (qr.1 + t, qr.2)
  · eff
  · dsimp only
    rw [mul_add, ← add_assoc, h.1, sub_add_cancel]
    exact ⟨rfl, h.2⟩

/-- Division by monic of given degree. (Use the "formal degree"
condition to also apply in a trivial ring.) -/
theorem can_divRemAt :
    Can (POLYR R, INPUT (p g : R[X]) (d : ℕ), ALL _ : g.natDegree ≤ d ∧ g.coeff d = 1,
      getE (p /ₘ g) ∧ₑ getE (p %ₘ g)) := by
  eff_intro' R p g d hg
  eff_obtain n hn := can_bound R p
  · eff
  eff_obtain qr h := can_divRemAt_aux R g d hg (n+1) p _
  · exact (natDegree_le_iff_degree_le.mp hn).trans_lt (WithBot.coe_lt_coe.mpr (show n < d + (n+1) by omega))
  · eff
  · eff
  · eff
  · eff
  · eff
  have espec : p /ₘ g = qr.1 ∧ p %ₘ g = qr.2 := by
    rcases subsingleton_or_nontrivial R with hR|hR
    · exact ⟨Subsingleton.elim .., Subsingleton.elim ..⟩
    have ne : g.coeff d ≠ 0 := by rw [hg.2]; exact one_ne_zero
    have monic := monic_of_natDegree_le_of_coeff_eq_one d hg.1 hg.2
    refine div_modByMonic_unique _ _ monic ⟨h.1, ?_⟩
    rw [degree_eq_natDegree monic.ne_zero, natDegree_eq_of_le_of_coeff_ne_zero hg.1 ne]
    exact h.2
  rw [espec.1, espec.2]
  eff

/-- Division by monic, assuming semidecidable equality on coefficients. -/
theorem can_divRem_monic :
    Can (POLYR R, semiEqE R ⟶ₑ
      INPUT p g : R[X], ALL _ : g.Monic,
      getE (p /ₘ g) ∧ₑ getE (p %ₘ g)) := by
  eff_intro' R p g h
  eff_obtain d hd := can_monic_index R g h
  · eff
  · eff
  · eff
  · eff
  eff_apply can_divRemAt R p g d hd eff_stop <;> eff

@[effect] theorem can_divRem :
    Can (POLYR R, decEqE R ⟶ₑ
      INPUT p g : R[X],
      getE (p /ₘ g) ∧ₑ getE (p %ₘ g)) := by
  eff_intro' R p g
  eff_cases h : g.Monic
  · eff
  · eff_apply can_divRem_monic R p g h eff_stop <;> eff
  · rw [divByMonic_eq_of_not_monic _ h, modByMonic_eq_of_not_monic _ h]
    eff

end Poly

/-- Operations on an effective Euclidean domain. -/
def euclideanOps (R : Type*) [EuclideanDomain R] [ERep R] : ETask :=
  ringOps R ∧ₑ decEqE R ∧ₑ getE (fun x y : R => x / y) ∧ₑ getE (fun x y : R => x % y)

namespace Euclidean

set_option synthInstance.maxSize 1024

@[effect low] theorem can_dvd :
    Can (ALL (R : Type*) [EuclideanDomain R] [ERep R],
      decEqE R ⟶ₑ getE (0 : R) ⟶ₑ getE (fun x y : R => x % y) ⟶ₑ
      getE (fun x y : R => x ∣ y)) := by
  simp only [← EuclideanDomain.mod_eq_zero]
  eff

local macro "EUCL " r:ident ", " b:term : term =>
  `(ALL ($r:ident : Type*) [EuclideanDomain $r] [DecidableEq $r] [ERep $r],
    euclideanOps $r ⟶ₑ $b)

@[effect] theorem can_gcd :
    Can (EUCL R, getE (@EuclideanDomain.gcd R _ _)) := by
  eff_intro' R
  let : LT R := ⟨EuclideanDomain.r⟩
  let : WellFoundedLT R := EuclideanDomain.r_wellFounded
  eff_rec ih on x y => x
  eff_cases h : x = 0
  · eff
  · rw [h, EuclideanDomain.gcd_zero_left]
    eff
  rw [EuclideanDomain.gcd_val]
  eff_apply ih (y % x) _ (EuclideanDomain.remainder_lt _ h) <;> eff

@[effect] theorem can_xgcdAux :
    Can (EUCL R, getE (@EuclideanDomain.xgcdAux R _ _)) := by
  eff_intro' R
  let : LT R := ⟨EuclideanDomain.r⟩
  let : WellFoundedLT R := EuclideanDomain.r_wellFounded
  eff_rec ih on x y z a b c => x
  eff_cases h : x = 0
  · eff
  · rw [h, EuclideanDomain.xgcd_zero_left]
    eff
  rw [EuclideanDomain.xgcdAux_rec h]
  eff_apply ih <;> first | exact EuclideanDomain.remainder_lt _ h | eff

@[effect] theorem can_xgcd :
    Can (EUCL R, getE (@EuclideanDomain.xgcd R _ _)) := by
  eff_intro' R
  unfold EuclideanDomain.xgcd
  eff

@[effect] theorem can_gcdA :
    Can (EUCL R, getE (@EuclideanDomain.gcdA R _ _)) := by
  eff_intro' R
  unfold EuclideanDomain.gcdA
  eff

@[effect] theorem can_gcdB :
    Can (EUCL R, getE (@EuclideanDomain.gcdB R _ _)) := by
  eff_intro' R
  unfold EuclideanDomain.gcdB
  eff

@[effect] theorem can_lcm :
    Can (EUCL R, getE (@EuclideanDomain.lcm R _ _)) := by
  eff_intro' R
  unfold EuclideanDomain.lcm
  eff

@[effect low] theorem can_isUnit :
    Can (ALL (R : Type*) [EuclideanDomain R] [ERep R],
      euclideanOps R ⟶ₑ INPUT x : R, getE (IsUnit x)) := by
  simp only [isUnit_iff_dvd_one]
  eff

@[effect low] theorem can_isCoprime :
    Can (ALL (R : Type*) [EuclideanDomain R] [ERep R],
      euclideanOps R ⟶ₑ INPUT x y : R, getE (IsCoprime x y)) := by
  classical
  simp only [← EuclideanDomain.gcd_isUnit_iff]
  eff

end Euclidean

namespace Poly
open Polynomial

local macro "POLYK " k:ident ", " b:term : term =>
  `(ALL ($k:ident : Type*) [Field $k] [ERep $k],
    fieldOps $k ⟶ₑ decEqE $k ⟶ₑ $b)

@[effect] theorem can_div :
    Can (POLYK K, getE (fun p q : K[X] => p / q)) := by
  simp only [Polynomial.div_def]
  eff

@[effect] theorem can_mod :
    Can (POLYK K, getE (fun p q : K[X] => p % q)) := by
  simp only [Polynomial.mod_def]
  eff

example :
    Can (POLYK K, INPUT p q : K[X], getE (p ∣ q) ∧ₑ getE (IsCoprime p q)) := by eff

@[effect] theorem can_separable :
    Can (POLYK K, getE (@Polynomial.Separable K _)) := by
  unfold Polynomial.Separable
  eff

local macro "POLYD " r:ident ", " b:term : term =>
  `(ALL ($r:ident : Type*) [CommRing $r] [IsDomain $r] [ERep $r], enumRing $r ⟶ₑ $b)

@[effect] theorem can_semi_splits :
    Can (POLYD R, INPUT p : R[X], semi p.Splits) := by
  eff_intro' R p
  eff_semi_via ∃ a : R, ∃ s : Multiset R, p = C a * (s.map fun x => X - C x).prod
  · eff
  · constructor
    · rintro ⟨a,s,rfl⟩
      apply (Splits.C _).mul
      apply Splits.multisetProd
      intro _ h
      obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp h
      exact Splits.X_sub_C _
    · exact fun h => ⟨_, _, h.eq_prod_roots⟩

theorem can_roots_ne_zero :
    Can (POLYD R, INPUT p : R[X], ALL (_ : p ≠ 0) (_ : p.Splits), getE p.roots) := by
  eff_intro' R p hp h
  eff_search_eq fun s => ∃ a : R, p = C a * (s.map fun x => X - C x).prod
  · intro s
    constructor
    · rintro ⟨a,e⟩
      have ne : a ≠ 0 := by
        rintro rfl
        simp at e
        exact hp e
      rw [e, roots_C_mul _ ne, roots_multiset_prod_X_sub_C]
    · rintro rfl
      exact ⟨_, h.eq_prod_roots⟩
  · eff
  · eff

@[effect] theorem can_roots_of_splits :
    Can (POLYD R, decEqE R ⟶ₑ INPUT p : R[X], ALL _ : p.Splits, getE p.roots) := by
  eff_intro' R p h
  eff_cases e : p = 0
  · eff
  · rw [e, roots_zero]; eff
  · eff_apply can_roots_ne_zero R p e h <;> eff

/-- Root finding over an enumerable effective algebraically closed field. -/
@[effect] theorem can_roots :
    Can (ALL (K : Type*) [Field K] [IsAlgClosed K] [ERep K],
      enumRing K ⟶ₑ decEqE K ⟶ₑ getE (@Polynomial.roots K _ _)) := by
  eff_intro' K p
  eff_apply can_roots_of_splits K p (IsAlgClosed.splits p) <;> eff

@[effect] theorem can_aroots :
    Can (ALL (R : Type*) (S : Type*) [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
      [ERep R] [ERep S], INPUT p : R[X], getE (p.map (algebraMap R S)).roots ⟶ₑ
      getE (p.aroots S)) := by
  simp only [aroots_def]
  eff

@[effect] theorem can_natTrailingDegree :
    Can (ALL (R : Type*) [Semiring R] [ERep R],
      addOps R ⟶ₑ decEqE R ⟶ₑ getE (@Polynomial.natTrailingDegree R _)) := by
  eff_intro' R
  eff_intro p
  eff_change getE (WithTop.untopD 0 p.support.min)
  eff

@[effect] theorem can_trailingCoeff :
    Can (ALL (R : Type*) [Semiring R] [ERep R],
      addOps R ⟶ₑ decEqE R ⟶ₑ getE (@Polynomial.trailingCoeff R _)) := by
  eff_intro' R
  unfold Polynomial.trailingCoeff
  eff

@[effect] theorem can_rootMultiplicity :
    Can (ALL (R : Type*) [CommRing R] [ERep R], ringOps R ⟶ₑ decEqE R ⟶ₑ
      getE (@Polynomial.rootMultiplicity R _)) := by
  eff_intro' R x p
  rw [rootMultiplicity_eq_natTrailingDegree]
  eff

/-- All monic divisors of a split polynomial over an effective field. -/
theorem can_monic_divisors_of_splits :
    Can (ALL (K : Type*) [Field K] [ERep K], enumField K ⟶ₑ
      INPUT p : K[X], ALL (_ : p ≠ 0) (_ : p.Splits),
      FIND s : Finset K[X], ∀ q, q ∈ s ↔ q.Monic ∧ q ∣ p) := by
  classical
  eff_intro' K p hp sp
  eff_use (p.roots.powerset.toFinset.image (fun t => (t.map fun x => X - C x).prod)).filter
    (fun q => q.Monic ∧ q ∣ p)
  · eff
  · intro q
    rw [Finset.mem_filter, and_iff_right_iff_imp]
    rintro ⟨h,d⟩
    exact Finset.mem_image.mpr
      ⟨q.roots, Multiset.mem_toFinset.mpr
        (Multiset.mem_powerset.mpr (roots.le_of_dvd hp d)),
       ((sp.of_dvd hp d).eq_prod_roots_of_monic h).symm⟩

@[effect] theorem can_mem_lifts :
    Can (ALL (R : Type*) (S : Type*) [Semiring R] [Semiring S] [ERep S] (f : R →+* S),
      addOps S ⟶ₑ decEqE S ⟶ₑ
      getE (fun x => x ∈ Set.range f) ⟶ₑ
      INPUT p : S[X], getE (p ∈ Polynomial.lifts f)) := by
  eff_intro' R S f p
  rw [lifts_iff_coeffs_subset_range]
  eff_change getE (∀ x ∈ p.coeffs, x ∈ Set.range f)
  eff

/-- Decide irreducibility using a decidable embedding in an enumerable splitting field. -/
theorem can_irreducible_of_split :
    Can (POLYK K, ALL (L : Type*) [Field L] [ERep L], enumField L ⟶ₑ
      INPUT f : K →+* L, getE (fun x => x ∈ Set.range f) ⟶ₑ
      INPUT p : K[X], ALL _ : (p.map f).Splits, getE (Irreducible p)) := by
  eff_intro' K L f p hp
  eff_cases e : p = 0
  · eff
  · eff_false
    exact fun h => h.ne_zero e
  eff_cases u : IsUnit p
  · eff
  · eff_false
    exact fun h => h.not_isUnit u
  eff_obtain s hs := can_monic_divisors_of_splits L _ (map_ne_zero e) hp
  · eff
  · eff
  eff_via ∀ q ∈ s, 0 < q.natDegree → q.natDegree ≤ p.natDegree / 2 → q ∉ lifts f
  · eff
  · apply propext
    rw [irreducible_iff_lt_natDegree_lt e u]
    constructor
    · intro h q m d dvd
      rw [Finset.mem_Ioc, ← natDegree_map (p := q) f] at d
      apply h (q.map f) ((hs _).mpr ⟨m.map f, (map_dvd_map f f.injective m).mpr dvd⟩) d.1 d.2
      exact (mem_lifts _).mpr ⟨_, rfl⟩
    · intro h q hq a b hqf
      obtain ⟨r, rfl⟩ := (mem_lifts _).mp hqf
      obtain ⟨m,dvd⟩ := (hs _).mp hq
      rw [monic_map_iff] at m
      rw [natDegree_map] at a b
      exact h r m (Finset.mem_Ioc.mpr ⟨a,b⟩) ((map_dvd_map f f.injective m).mp dvd)

theorem can_irreducible_embed :
    Can (POLYK K, ALL (L : Type*) [Field L] [ERep L] [IsAlgClosed L], enumField L ⟶ₑ
      INPUT f : K →+* L, getE (fun x => x ∈ Set.range f) ⟶ₑ
      INPUT p : K[X], getE (Irreducible p)) := by
  eff_intro' K L f p
  eff_apply can_irreducible_of_split K L f p (IsAlgClosed.splits _) <;> eff

@[effect low] theorem can_minpoly :
    Can (ALL (K : Type*) (A : Type*) [Field K] [Ring A] [IsDomain A]
      [Algebra K A] [ERep K] [ERep A],
      enumRing K ⟶ₑ semiringOps A ⟶ₑ getE (algebraMap K A) ⟶ₑ semiEqE A ⟶ₑ
      (INPUT p : K[X], semi (Irreducible p)) ⟶ₑ
      INPUT x : A, ALL _ : IsIntegral K x, getE (minpoly K x)) := by
  eff_intro' K A x hx
  eff_search_eq fun p => Irreducible p ∧ p.Monic ∧ aeval x p = 0
  · intro p
    constructor
    · exact fun ⟨h,m,e⟩ => minpoly.eq_of_irreducible_of_monic h e m
    · rintro rfl
      exact ⟨minpoly.irreducible hx, minpoly.monic hx, minpoly.aeval _ _⟩
  · eff
  · eff

@[effect low] theorem can_minpoly_integral :
    Can (ALL (K : Type*) (A : Type*) [Field K] [Ring A] [IsDomain A]
      [Algebra K A] [ERep K] [ERep A],
      enumRing K ⟶ₑ semiringOps A ⟶ₑ getE (algebraMap K A) ⟶ₑ semiEqE A ⟶ₑ
      (INPUT p : K[X], semi (Irreducible p)) ⟶ₑ
      ALL [Algebra.IsIntegral K A], getE (fun x : A => minpoly K x)) := by
  eff_intro' K A x
  eff_apply can_minpoly K A x (Algebra.IsIntegral.isIntegral _) <;> eff

end Poly
end OAI.NumberTheory.Transcendence.Effective
