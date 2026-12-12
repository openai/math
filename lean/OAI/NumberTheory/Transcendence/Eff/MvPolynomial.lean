module

public import OAI.NumberTheory.Transcendence.Eff.Polynomial
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Division

/-!
# Effective multivariate polynomials

* Basic operations inherited from add-monoid algebras. Does not require
  decidable equality on the variables. If the variables and coefficients
  have semidecidable equality, so do polynomials.
* `can_sparse` or `eff_destruct!`: write as a sum of monomials.
  `can_induction`: zero, constants, add and multiply-by-variable.
* `can_liftAdd` for additive functions, `can_lift` for ring homs.
* Substitution, renaming, some degree and support operations,
  and various equivalences for rearranging variables.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Mv

open MvPolynomial

local macro "MV " r:ident s:ident ", " b:term : term =>
  `(ALL ($r:ident : Type*) ($s:ident : Type*) [CommSemiring $r] [ERep $s] [ERep $r], $b)

@[effect] theorem can_monomial :
    Can (MV R σ, getE (@MvPolynomial.monomial R σ _)) := by
  eff_intro' R σ s r
  eff_change getE (AddMonoidAlgebra.single s r)
  eff

@[effect] theorem can_X :
    Can (MV R σ, getE (1 : R) ⟶ₑ getE (@MvPolynomial.X R σ _)) := by
  eff_intro' R σ i
  eff_change getE (monomial (Finsupp.single i 1) (1 : R))
  eff

@[effect] theorem can_C :
    Can (MV R σ, getE (@MvPolynomial.C R σ _)) := by
  eff_intro' R σ r
  rw [C_apply]
  eff

@[effect] theorem can_coeff :
    Can (MV R σ, decEqE σ ⟶ₑ addOps R ⟶ₑ getE (@MvPolynomial.coeff σ R _)) := by
  eff_intro' R σ
  unfold MvPolynomial.coeff
  eff

@[effect] theorem can_lcoeff :
    Can (MV R σ, decEqE σ ⟶ₑ addOps R ⟶ₑ getE (@MvPolynomial.lcoeff R σ _)) := by
  eff_intro' R σ s p
  eff_change getE (MvPolynomial.coeff s p)
  eff

@[effect] theorem can_support :
    Can (MV R σ, decEqE σ ⟶ₑ addOps R ⟶ₑ decEqE R ⟶ₑ getE (@MvPolynomial.support R σ _)) := by
  eff_intro' R σ
  unfold MvPolynomial.support
  eff

@[effect] theorem can_coeffs :
    Can (MV R σ, decEqE σ ⟶ₑ addOps R ⟶ₑ decEqE R ⟶ₑ getE (@MvPolynomial.coeffs R σ _)) := by
  eff_intro' R σ
  unfold MvPolynomial.coeffs
  eff

@[effect] theorem can_degrees :
    Can (MV R σ, decEqE σ ⟶ₑ addOps R ⟶ₑ decEqE R ⟶ₑ getE (@MvPolynomial.degrees R σ _)) := by
  eff_intro' R σ
  unfold MvPolynomial.degrees
  eff

@[effect] theorem can_totalDegree :
    Can (MV R σ,
      decEqE σ ⟶ₑ addOps R ⟶ₑ decEqE R ⟶ₑ getE (@MvPolynomial.totalDegree R σ _)) := by
  eff_intro' R σ
  unfold MvPolynomial.totalDegree
  eff

@[effect] theorem can_vars :
    Can (MV R σ, decEqE σ ⟶ₑ addOps R ⟶ₑ decEqE R ⟶ₑ getE (@MvPolynomial.vars R σ _)) := by
  eff_intro' R σ
  unfold MvPolynomial.vars
  eff

@[effect] theorem can_degreeOf :
    Can (MV R σ, decEqE σ ⟶ₑ addOps R ⟶ₑ decEqE R ⟶ₑ getE (@MvPolynomial.degreeOf R σ _)) := by
  eff_intro' R σ
  unfold MvPolynomial.degreeOf
  eff

/-- Expand as a list of monomials. -/
theorem can_sparse :
    Can (MV R σ, INPUT p : MvPolynomial σ R, FIND l : List ((σ →₀ ℕ) × R),
      p = (l.map fun t => monomial t.1 t.2).sum) := by
  eff_intro' R σ p
  eff_have sp : getE (AddMonoidAlgebra.coeff p)
  · eff
  eff_obtain l h := sp
  eff_use l
  · eff
  · apply AddMonoidAlgebra.coeff_injective
    rw [← h]
    clear * - R σ l
    induction l with
    | nil => simp [sparseSum]
    | cons _ _ ih =>
      rw [sparse_cons, ih, List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add]
      rw [← AddMonoidAlgebra.coeff_single]
      rfl

@[effect] theorem splitOn_mv :
    Can (MV R σ, INPUT p : MvPolynomial σ R, ALL A : ETask,
      eCase (INPUT l : List ((σ →₀ ℕ) × R),
        ALL _ : p = (l.map fun t => monomial t.1 t.2).sum, A) ⟶ₑ
      splitOnE p A) := by
  eff_intro' R σ p A +h
  eff_obtain l hl := can_sparse R σ p
  · eff
  eff_change A
  eff_apply h l hl
  eff

/-- Induct on a natural exponent by adding a single variable. -/
theorem can_exp_induction :
    Can (ALL (σ : Type*) [ERep σ] (motive : (σ →₀ ℕ) → ETask),
      motive 0 ⟶ₑ
      (INPUT (m : σ →₀ ℕ) (i : σ), motive m ⟶ₑ motive (m + Finsupp.single i 1)) ⟶ₑ
      INPUT m, motive m) := by
  classical
  eff_intro' σ motive m
  eff_have : INPUT s : Multiset σ, motive (Multiset.toFinsupp s)
  · eff_intro s
    eff_destruct! s with [l]
    eff_have : INPUT l : List σ, motive (Multiset.toFinsupp (l : Multiset σ))
    · eff_list_induction i t _
      · simp; eff
      · eff_change motive (Multiset.toFinsupp (i ::ₘ (t : Multiset σ)))
        rw [← Multiset.singleton_add, add_comm,
          map_add, Multiset.toFinsupp_singleton]
        eff
    eff
  rw [← Finsupp.toMultiset_toFinsupp m]
  eff

/-- Induction with a monomial step. -/
theorem can_induction_monomial :
    Can (MV R σ, ALL motive : MvPolynomial σ R → ETask,
      motive 0 ⟶ₑ
      (INPUT m r, motive (monomial m r)) ⟶ₑ
      (INPUT p q, motive p ⟶ₑ motive q ⟶ₑ motive (p + q)) ⟶ₑ
      INPUT p, motive p) := by
  eff_intro' R σ motive p
  eff_destruct! p with [l]
  eff_have : INPUT l : List ((σ →₀ ℕ) × R), motive (l.map fun t => monomial t.1 t.2).sum
  · eff_list_induction t ts _
    · simp; eff
    · rw [List.map_cons, List.sum_cons]
      eff
  eff

/-- Effective induction with zero, constants, addition and multiplication by variables.
We explicitly ask for zero, as a zero coefficient might not come with a name. -/
theorem can_induction :
    Can (MV R σ, ALL motive : MvPolynomial σ R → ETask,
      motive 0 ⟶ₑ
      (INPUT r, motive (C r)) ⟶ₑ
      (INPUT p q, motive p ⟶ₑ motive q ⟶ₑ motive (p + q)) ⟶ₑ
      (INPUT p i, motive p ⟶ₑ motive (p * X i)) ⟶ₑ
      INPUT p, motive p) := by
  eff_intro' R σ motive
  eff_apply can_induction_monomial R σ motive
  · eff
  · eff_intro m r
    eff_apply can_exp_induction σ (fun s => motive (monomial s r)) m
    · rw [← C_apply]; eff
    · simp only [monomial_add_single, pow_one]
      eff
    · eff
  · eff

/-- Compute a semiring hom by computing constants and images of variables. -/
theorem can_lift :
    Can (MV R σ, ALL (S : Type*) [Semiring S] [ERep S] (f : MvPolynomial σ R →+* S),
      addOps S ⟶ₑ getE (fun x y : S => x * y) ⟶ₑ
      (INPUT r, getE (f (C r))) ⟶ₑ
      (INPUT i, getE (f (X i))) ⟶ₑ
      getE f) := by
  eff_intro' R σ S f
  eff_apply can_induction R σ (fun p => getE (f p))
  · rw [map_zero]; eff
  · eff
  · simp only [map_add]; eff
  · simp only [map_mul]; eff

@[effect] theorem can_eval₂Hom :
    Can (MV R σ, ALL (S : Type*) [CommSemiring S] [ERep S],
      addOps S ⟶ₑ getE (fun x y : S => x * y) ⟶ₑ getE (@MvPolynomial.eval₂Hom R S σ _ _)) := by
  eff_intro' R σ S f g
  eff_apply can_lift
  · eff
  · eff
  · simp; eff
  · simp; eff

@[effect] theorem can_eval₂ :
    Can (MV R σ, ALL (S : Type*) [CommSemiring S] [ERep S],
      addOps S ⟶ₑ getE (fun x y : S => x * y) ⟶ₑ getE (@MvPolynomial.eval₂ R S σ _ _)) := by
  eff_intro' R σ S f g p
  eff_change getE (eval₂Hom f g p)
  eff

@[effect] theorem can_eval :
    Can (MV R σ,
      addOps R ⟶ₑ getE (fun x y : R => x * y) ⟶ₑ getE (@MvPolynomial.eval R σ _)) := by
  eff_intro' R σ g
  eff_change getE (eval₂Hom (RingHom.id R) g)
  eff

@[effect] theorem can_aeval :
    Can (MV R σ, ALL (S : Type*) [CommSemiring S] [ERep S] [Algebra R S],
      addOps S ⟶ₑ getE (fun x y : S => x * y) ⟶ₑ getE (algebraMap R S) ⟶ₑ getE (@MvPolynomial.aeval R S σ _ _ _)) := by
  eff_intro' R σ S g
  eff_change getE (eval₂Hom (algebraMap R S) g)
  eff

/-- Compute additive maps by computing on monomials. -/
theorem can_liftAdd :
    Can (MV R σ, ALL (M : Type*) [AddMonoid M] [ERep M] (f : MvPolynomial σ R → M)
      (_ : f 0 = 0) (_ : ∀ p q, f (p + q) = f p + f q),
      addOps M ⟶ₑ
      (INPUT m r, getE (f (monomial m r))) ⟶ₑ
      getE f) := by
  eff_intro' R σ M f z add
  eff_apply can_induction_monomial R σ (fun p => getE (f p))
  · rw [z]; eff
  · eff
  · simp only [add]; eff

@[effect] theorem can_constantCoeff :
    Can (MV R σ, addOps R ⟶ₑ getE (@MvPolynomial.constantCoeff R σ _)) := by
  eff_intro' R σ
  eff_apply can_induction R σ (fun p => getE (constantCoeff p))
  · rw [map_zero]; eff
  · simp; eff
  · simp only [map_add]; eff
  · simp; eff

@[effect] theorem can_map :
    Can (MV R σ, ALL (S : Type*) [CommSemiring S] [ERep S],
      getE (@MvPolynomial.map R S σ _ _)) := by
  eff_intro' R σ S f
  eff_rep
  eff_apply can_liftAdd
  · exact map_zero _
  · exact map_add _
  · eff
  · simp only [map_monomial]; eff

@[effect] theorem can_rename :
    Can (MV R σ, ALL (τ : Type*) [ERep τ], getE (@MvPolynomial.rename σ τ R _)) := by
  eff_intro' R σ τ f
  eff_rep
  eff_apply can_liftAdd
  · exact map_zero _
  · exact map_add _
  · eff
  · simp only [rename_monomial]; eff

@[effect] theorem can_renameEquiv :
    Can (MV R σ, ALL (τ : Type*) [ERep τ], getE (@MvPolynomial.renameEquiv σ τ R _)) := by
  eff_intro' R σ τ f
  eff_split
  · eff_change getE (rename (R := R) f)
    eff
  · eff_change getE (rename (R := R) f.symm)
    eff

@[effect] theorem can_mapAlgHom :
    Can (MV R σ, ALL (S : Type*) [CommSemiring S] [ERep S]
        (A : Type*) [CommSemiring A] [Algebra A R] [Algebra A S],
      getE (@MvPolynomial.mapAlgHom A R S σ _ _ _ _ _)) := by
  eff_intro' R σ S A f
  eff_change getE (MvPolynomial.map (σ := σ) f.toRingHom)
  eff

@[effect] theorem can_mul_monomial_one :
    Can (MV R σ, getE (fun (m : σ →₀ ℕ) (p : MvPolynomial σ R) => p * monomial m 1)) := by
  eff_intro' R σ m
  eff_apply can_liftAdd
  · exact zero_mul _
  · exact fun _ _ => add_mul ..
  · eff
  · simp only [monomial_mul_monomial, mul_one]
    eff

@[effect] theorem can_mul_X :
    Can (MV R σ, getE (fun (p : MvPolynomial σ R) (i : σ) => p * X i)) := by
  eff_intro' R σ p i
  eff_change getE (p * monomial (Finsupp.single i 1) 1)
  eff

@[effect] theorem can_bind₂ :
    Can (MV R σ, ALL (S : Type*) [CommSemiring S] [ERep S],
      getE (@MvPolynomial.bind₂ σ R S _ _)) := by
  eff_intro' R σ S f
  eff_rep
  eff_apply can_liftAdd
  · exact map_zero _
  · exact map_add _
  · eff
  · simp only [bind₂_monomial]; eff

@[effect] theorem can_bind₁ :
    Can (MV R σ, ALL (τ : Type*) [ERep τ],
      getE (fun x y : R => x * y) ⟶ₑ getE (@MvPolynomial.bind₁ σ τ R _)) := by
  eff_intro' R σ
  unfold MvPolynomial.bind₁
  eff

@[effect] theorem can_pderiv :
    Can (MV R σ, decEqE σ ⟶ₑ addOps R ⟶ₑ INPUT i : σ, getE ⇑(pderiv (R := R) i)) := by
  eff_intro' R σ i
  eff_apply can_liftAdd
  · exact map_zero _
  · exact map_add _
  · eff
  · simp only [pderiv_monomial, ← nsmul_eq_mul']
    eff

@[effect] theorem can_divMonomial :
    Can (MV R σ, decEqE σ ⟶ₑ getE (@MvPolynomial.divMonomial σ R _)) := by
  classical
  eff_intro' R σ p m
  unfold divMonomial AddMonoidAlgebra.divOf
  eff_apply AddMA.can_ofCoeff
  eff_apply can_finsupp_comapDomain _ _ _ (m + ·)
    (fun e => if m ≤ e then some (e - m) else none) _
  · intro e e'
    dsimp only
    constructor
    · split
      · rename_i h
        rw [Option.some.injEq, tsub_eq_iff_eq_add_of_le h]
        exact fun h' => (add_comm _ _).trans h'.symm
      · simp
    · rintro rfl
      simp
  · eff
  · eff

@[effect] theorem can_modMonomial :
    Can (MV R σ, decEqE σ ⟶ₑ getE (@MvPolynomial.modMonomial σ R _)) := by
  eff_intro' R σ p m
  unfold modMonomial AddMonoidAlgebra.modOf
  eff_apply AddMA.can_ofCoeff
  eff_apply can_finsupp_filter
  · simp only [← le_iff_exists_add]
    eff
  · eff

section
open AddMonoidAlgebra

local macro "MAS " r:ident m:ident n:ident ", " b:term : term =>
  `(ALL ($r:ident : Type*) ($m:ident : Type*) ($n:ident : Type*) [Semiring $r]
    [AddMonoid $m] [AddMonoid $n] [ERep $r] [ERep $m] [ERep $n], $b)

@[effect] theorem can_ma_curryRingEquiv :
    Can (MAS R M N, getE (@curryRingEquiv R M N _ _ _)) := by
  eff_intro' R M N
  eff_split
  · eff_apply AddMA.can_liftAdd
    · exact map_zero _
    · exact map_add _
    · eff
    · eff_intro mn r
      eff_destruct! mn with [m n]
      rw [curryRingEquiv_single]
      eff
  · eff_apply AddMA.can_liftAdd
    · exact map_zero _
    · exact map_add _
    · eff
    · eff_intro m
      eff_apply AddMA.can_liftAdd R N _
        (fun x => curryRingEquiv.symm (AddMonoidAlgebra.single m x)) _ _
      · simp
      · simp
      · eff
      · simp only [curryRingEquiv_symm_single]
        eff

@[effect] theorem can_ma_mapDomainRingEquiv :
    Can (MAS R M N, INPUT e : M ≃+ N, getE (mapDomainRingEquiv R e)) := by
  eff_intro' R M N (e,h)
  eff_change (getE ⇑e ∧ₑ getE ⇑e.symm) at h
  eff_split
  · eff_change getE (AddMonoidAlgebra.mapDomain (R := R) e)
    eff
  · eff_change getE (AddMonoidAlgebra.mapDomain (R := R) e.symm)
    eff

@[effect] theorem can_addEquiv_prodComm :
    Can (ALL (M : Type*) (N : Type*) [AddZeroClass M] [AddZeroClass N] [ERep M] [ERep N],
      getE (@AddEquiv.prodComm M N _ _)) := by
  eff_intro' M N
  eff_change getE (Equiv.prodComm M N)
  eff

@[effect] theorem can_ma_commRingEquiv :
    Can (MAS R M N, getE (@AddMonoidAlgebra.commRingEquiv R M N _ _ _)) := by
  unfold AddMonoidAlgebra.commRingEquiv
  eff

end

@[effect] theorem can_sumRingEquiv :
    Can (MV R σ, ALL (τ : Type*) [ERep τ], getE (sumRingEquiv R σ τ)) := by
  eff_intro' R σ
  unfold MvPolynomial.sumRingEquiv
  eff

@[effect] theorem can_sumAlgEquiv :
    Can (MV R σ, ALL (τ : Type*) [ERep τ], getE (sumAlgEquiv R σ τ)) := by
  eff_intro' R σ τ
  eff_change getE (sumRingEquiv R σ τ)
  eff

@[effect] theorem can_commAlgEquiv :
    Can (MV R σ, ALL (τ : Type*) [ERep τ], getE (commAlgEquiv R σ τ)) := by
  eff_intro' R σ τ
  eff_change getE (@AddMonoidAlgebra.commRingEquiv R (τ →₀ ℕ) (σ →₀ ℕ) _ _ _)
  eff

@[effect] theorem can_mapEquiv :
    Can (MV R σ, ALL (S : Type*) [CommSemiring S] [ERep S],
      getE (@MvPolynomial.mapEquiv R S σ _ _)) := by
  eff_intro' R σ S f
  eff_split <;> eff_intro p <;>
    simp only [mapEquiv_symm, mapEquiv_apply] <;> eff

@[effect] theorem can_mapAlgEquiv :
    Can (MV R σ, ALL (S : Type*) [CommSemiring S] [ERep S]
        (A : Type*) [CommSemiring A] [Algebra A R] [Algebra A S],
      getE (@MvPolynomial.mapAlgEquiv A σ _ R S _ _ _ _)) := by
  eff_intro' R σ S A f
  eff_change getE (mapEquiv σ f.toRingEquiv)
  eff

@[effect] theorem can_uniqueAlgEquiv :
    Can (MV R σ, ALL [Unique σ], enumerate σ ⟶ₑ getE (uniqueAlgEquiv R σ)) := by
  eff_intro' R σ
  eff_have : getE (default : σ)
  · eff_obtain x := can_element σ (by infer_instance)
    · eff
    rw [← Unique.eq_default x]; eff
  eff_have : decEqE σ
  · eff_intro x y
    eff_true
    exact Subsingleton.elim ..
  eff_split
  · eff_change getE ⇑(uniqueAlgEquiv R σ)
    eff_apply can_liftAdd
    · exact map_zero _
    · exact map_add _
    · eff
    · simp only [uniqueAlgEquiv_monomial]; eff
  · eff_change getE ⇑(uniqueAlgEquiv R σ).symm
    eff_apply Poly.can_liftAdd
    · exact map_add _
    · eff
    · rw [map_zero]; eff
    · eff_intro n r
      eff_via monomial (Finsupp.single default n) r
      · eff
      · rw [← uniqueAlgEquiv_symm_monomial, Finsupp.single_eq_same]

@[effect] theorem can_isEmptyRingEquiv :
    Can (MV R σ, ALL [IsEmpty σ], addOps R ⟶ₑ getE (isEmptyRingEquiv R σ)) := by
  eff_intro' R σ
  eff_split
  · eff_change getE (@constantCoeff R σ _); eff
  · eff_intro r
    rw [isEmptyRingEquiv_symm_apply]
    eff

@[effect] theorem can_isEmptyAlgEquiv :
    Can (MV R σ, ALL [IsEmpty σ], addOps R ⟶ₑ getE (isEmptyAlgEquiv R σ)) := by
  eff_intro' R σ
  eff_change getE (isEmptyRingEquiv R σ)
  eff

@[effect] theorem can_toMvPolynomial :
    Can (MV R σ, getE (@Polynomial.toMvPolynomial R σ _)) := by
  eff_intro' R σ i
  rw [Polynomial.toMvPolynomial_eq_rename_comp]
  eff

@[effect] theorem can_Poly_aevalTower :
    Can (ALL (R : Type*) (S : Type*) (A : Type*) [CommSemiring R]
      [CommSemiring S] [CommSemiring A] [Algebra S R] [Algebra S A] [ERep R] [ERep A],
      semiringOps A ⟶ₑ
      getE (@Polynomial.aevalTower R S A _ _ _ _ _)) := by
  eff_intro' R S A f x p
  eff_change getE (Polynomial.eval₂ f.toRingHom x p)
  eff

@[effect] theorem can_aevalTower :
    Can (MV R σ, ALL (S : Type*) (A : Type*) [CommSemiring S] [CommSemiring A]
        [Algebra S R] [Algebra S A] [ERep A],
      semiringOps A ⟶ₑ getE (@MvPolynomial.aevalTower R σ _ S A _ _ _ _)) := by
  eff_intro' R σ S A f g p
  eff_change getE (MvPolynomial.eval₂ f.toRingHom g p)
  eff

@[effect] theorem can_optionEquivLeft :
    Can (MV R σ, mulOps R ⟶ₑ getE (optionEquivLeft R σ)) := by
  eff_intro' R σ
  unfold MvPolynomial.optionEquivLeft
  eff

@[effect] theorem can_optionEquivRight :
    Can (MV R σ, mulOps R ⟶ₑ getE (optionEquivRight R σ)) := by
  eff_intro' R σ
  unfold MvPolynomial.optionEquivRight
  eff

@[effect] theorem can_std_finSuccEquiv' :
    Can (ALL n, getE (@_root_.finSuccEquiv' n)) := by
  eff_expand _root_.finSuccEquiv' Option.casesOn'
  eff

@[effect] theorem can_std_finSuccEquiv :
    Can (ALL n, getE (_root_.finSuccEquiv n)) := by
  unfold _root_.finSuccEquiv
  eff

@[effect] theorem can_finSuccEquiv :
    Can (ALL (R : Type*) [CommSemiring R] [ERep R] (n : ℕ), mulOps R ⟶ₑ
      getE (MvPolynomial.finSuccEquiv R n)) := by
  unfold MvPolynomial.finSuccEquiv
  eff

/-- Over decidable variables, produce a finite superset of the support. -/
theorem can_support_bound :
    Can (MV R σ, decEqE σ ⟶ₑ INPUT p : MvPolynomial σ R,
      FIND s, p.support ⊆ s) := by
  eff_intro' R σ p
  eff_apply can_finsupp_bound _ _ (AddMonoidAlgebra.coeff p) <;> eff

set_option maxHeartbeats 1000000 in
/-- To produce a multivariable polynomial it suffices to bound its
support and provide coefficients there. -/
theorem can_of_coeff :
    Can (MV R σ, ALL p : MvPolynomial σ R, INPUT s, ALL _ : p.support ⊆ s,
      (INPUT m, ALL _ : m ∈ s, getE (MvPolynomial.coeff m p)) ⟶ₑ
      getE p) := by
  eff_intro' R σ p
  eff_apply can_finsupp_of_bound _ _ (AddMonoidAlgebra.coeff p) eff_stop

end OAI.NumberTheory.Transcendence.Effective.Mv
