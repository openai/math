module

public import OAI.NumberTheory.Transcendence.Eff.Finsupp

/-! # Effective monoid algebras -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

@[effect] theorem can_ringHom_toAddMonoidHom :
    Can (ALL (R : Type*) (S : Type*) [NonAssocSemiring R] [NonAssocSemiring S] [ERep R] [ERep S],
      INPUT f : R →+* S, getE f.toAddMonoidHom) := by
  eff_intro' R S f x
  eff_change getE (f x)
  eff

local macro "AMA " r:ident m:ident ", " b:term : term =>
  `(ALL ($r:ident : Type*) ($m:ident : Type*) [Semiring $r] [ERep $r] [ERep $m], $b)

namespace AddMA
open AddMonoidAlgebra

@[effect] theorem can_coeff :
    Can (AMA R M, getE (@AddMonoidAlgebra.coeff R M _)) := by
  eff_intro' R M (x,h)
  eff_apply h

@[effect] theorem can_ofCoeff :
    Can (AMA R M, getE (@AddMonoidAlgebra.ofCoeff R M _)) := by
  eff_intro' R M (x,h)
  eff_apply h

@[effect] theorem can_coeffAddEquiv :
    Can (AMA R M, getE (@AddMonoidAlgebra.coeffAddEquiv R M _)) := by
  eff_intro' R M
  eff_split
  · eff_change getE (@AddMonoidAlgebra.coeff R M _)
    eff
  · eff_change getE (@AddMonoidAlgebra.ofCoeff R M _)
    eff

@[effect] theorem can_single :
    Can (AMA R M, getE (@AddMonoidAlgebra.single R M _)) := by
  eff_intro' R M m r
  eff_rep
  simp
  eff

@[effect] theorem can_singleAddHom :
    Can (AMA R M, getE (@AddMonoidAlgebra.singleAddHom R M _)) := by
  eff_intro' R M m r
  eff_change getE (AddMonoidAlgebra.single m r)
  eff

@[effect] theorem can_zero :
    Can (AMA R M, getE (0 : AddMonoidAlgebra R M)) := by
  eff_intro' R M
  eff_rep
  simp
  eff

@[effect] theorem can_add :
    Can (AMA R M, getE (fun x y : AddMonoidAlgebra R M => x + y)) := by
  eff_intro' R M x y
  eff_rep
  simp
  eff

@[effect] theorem can_one :
    Can (AMA R M, ALL [Zero M],
      getE (0 : M) ⟶ₑ getE (1 : R) ⟶ₑ getE (1 : AddMonoidAlgebra R M)) := by
  eff_intro' R M
  rw [AddMonoidAlgebra.one_def]
  eff

@[effect] theorem can_smul :
    Can (AMA R M, ALL (S : Type*) [ERep S] [DistribSMul S R],
      smulOps S R ⟶ₑ smulOps S (AddMonoidAlgebra R M)) := by
  eff_intro' R M S s x
  eff_rep
  simp
  eff

@[effect] theorem can_neg :
    Can (ALL (R : Type*) (M : Type*) [Ring R] [ERep R] [ERep M],
      getE (fun x : R => -x) ⟶ₑ getE (fun x : AddMonoidAlgebra R M => -x)) := by
  eff_intro' R M x
  eff_rep
  rw [AddMonoidAlgebra.coeff_neg]
  eff

@[effect] theorem can_enum :
    Can (AMA R M, enumerate R ⟶ₑ enumerate M ⟶ₑ enumerate (AddMonoidAlgebra R M)) := by
  eff_intro' R M
  eff_enum AddMonoidAlgebra.ofCoeff
  · exact fun x => ⟨_, ofCoeff_coeff x⟩
  · eff
  · eff

@[effect] theorem can_semiEq :
    Can (AMA R M, addOps R ⟶ₑ semiEqE R ⟶ₑ semiEqE M ⟶ₑ semiEqE (AddMonoidAlgebra R M)) := by
  eff_intro' R M x y
  rw [← AddMonoidAlgebra.coeff_injective.eq_iff]
  eff

@[effect] theorem can_decEq :
    Can (AMA R M, addOps R ⟶ₑ decEqE R ⟶ₑ decEqE M ⟶ₑ decEqE (AddMonoidAlgebra R M)) := by
  eff_intro' R M x y
  rw [← AddMonoidAlgebra.coeff_injective.eq_iff]
  eff

@[effect] theorem can_map :
    Can (AMA R M, ALL (S : Type*) [Semiring S] [ERep S],
      getE (@AddMonoidAlgebra.map R S M _ _)) := by
  eff_intro' R M S f x
  eff_rep
  eff_change getE (Finsupp.mapRange.addMonoidHom f x.coeff)
  eff

@[effect] theorem can_mapRingHom :
    Can (AMA R M, ALL (S : Type*) [Semiring S] [ERep S] [AddMonoid M],
      getE (@AddMonoidAlgebra.mapRingHom R S M _ _ _)) := by
  eff_intro' R M S f x
  eff_change getE (AddMonoidAlgebra.map f.toAddMonoidHom x)
  eff

@[effect] theorem can_mapDomain :
    Can (AMA R M, ALL (N : Type*) [ERep N], getE (@AddMonoidAlgebra.mapDomain R M N _)) := by
  eff_intro' R M N f x
  eff_rep
  rw [AddMonoidAlgebra.coeff_mapDomain]
  eff

/-- Compute an additive map out of a monoid algebra. -/
theorem can_liftAdd :
    Can (AMA R M, ALL (N : Type*) [AddMonoid N] [ERep N]
      (f : AddMonoidAlgebra R M → N) (_ : f 0 = 0) (_ : ∀ x y, f (x + y) = f x + f y),
      addOps N ⟶ₑ
      (INPUT m r, getE (f (AddMonoidAlgebra.single m r))) ⟶ₑ
      getE f) := by
  eff_intro' R M N f z add
  eff_intro x
  rw [← ofCoeff_coeff x]
  eff_apply Vector.finsupp_lift M R N (fun x => f (AddMonoidAlgebra.ofCoeff x)) _ _ x.coeff
  · exact z
  · exact fun _ _ => add _ _
  · eff
  · eff_change (INPUT m r, getE (f (AddMonoidAlgebra.single m r)))
    eff
  · eff

@[effect] theorem can_mul :
    Can (AMA R M, ALL [Add M],
      getE (fun r s : R => r * s) ⟶ₑ getE (fun x y : M => x + y) ⟶ₑ
      getE (fun x y : AddMonoidAlgebra R M => x * y)) := by
  eff_intro' R M x
  eff_apply can_liftAdd
  · simp
  · exact mul_add _
  · eff
  · eff_intro m r
    eff_apply can_liftAdd R M _ (· * _) _ _ x
    · simp
    · exact fun _ _ => add_mul ..
    · eff
    · simp only [single_mul_single]
      eff
    · eff

@[effect] theorem can_algebraMap :
    Can (AMA R M, ALL [AddMonoid M] (S : Type*) [CommSemiring S] [Algebra S R] [ERep S],
      getE (0 : M) ⟶ₑ getE (algebraMap S R) ⟶ₑ
      getE (algebraMap S (AddMonoidAlgebra R M))) := by
  eff_intro' R M S s
  eff_change getE (AddMonoidAlgebra.single (0 : M) (algebraMap S R s))
  eff

open scoped AlgebraMonoidAlgebra in
@[effect] theorem can_algebraMap' :
    Can (ALL (R : Type*) (S : Type*) (M : Type*) [CommSemiring R] [CommSemiring S]
      [AddCommMonoid M] [Algebra R S] [ERep R] [ERep S] [ERep M],
      getE (algebraMap R S) ⟶ₑ
      getE (algebraMap (AddMonoidAlgebra R M) (AddMonoidAlgebra S M))) := by
  simp only [AddMonoidAlgebra.algebraMap_def]
  eff

end AddMA

namespace MulMA
open MonoidAlgebra

@[effect] theorem can_coeff :
    Can (AMA R M, getE (@MonoidAlgebra.coeff R M _)) := by
  eff_intro' R M (x,h)
  eff_apply h

@[effect] theorem can_ofCoeff :
    Can (AMA R M, getE (@MonoidAlgebra.ofCoeff R M _)) := by
  eff_intro' R M (x,h)
  eff_apply h

@[effect] theorem can_coeffAddEquiv :
    Can (AMA R M, getE (@MonoidAlgebra.coeffAddEquiv R M _)) := by
  eff_intro' R M
  eff_split
  · eff_change getE (@MonoidAlgebra.coeff R M _)
    eff
  · eff_change getE (@MonoidAlgebra.ofCoeff R M _)
    eff

@[effect] theorem can_single :
    Can (AMA R M, getE (@MonoidAlgebra.single R M _)) := by
  eff_intro' R M m r
  eff_rep
  simp
  eff

@[effect] theorem can_singleAddHom :
    Can (AMA R M, getE (@MonoidAlgebra.singleAddHom R M _)) := by
  eff_intro' R M m r
  eff_change getE (MonoidAlgebra.single m r)
  eff

@[effect] theorem can_zero :
    Can (AMA R M, getE (0 : MonoidAlgebra R M)) := by
  eff_intro' R M
  eff_rep
  simp
  eff

@[effect] theorem can_add :
    Can (AMA R M, getE (fun x y : MonoidAlgebra R M => x + y)) := by
  eff_intro' R M x y
  eff_rep
  simp
  eff

@[effect] theorem can_one :
    Can (AMA R M, ALL [One M],
      getE (1 : M) ⟶ₑ getE (1 : R) ⟶ₑ getE (1 : MonoidAlgebra R M)) := by
  eff_intro' R M
  rw [MonoidAlgebra.one_def]
  eff

@[effect] theorem can_smul :
    Can (AMA R M, ALL (S : Type*) [ERep S] [DistribSMul S R],
      smulOps S R ⟶ₑ smulOps S (MonoidAlgebra R M)) := by
  eff_intro' R M S s x
  eff_rep
  simp
  eff

@[effect] theorem can_neg :
    Can (ALL (R : Type*) (M : Type*) [Ring R] [ERep R] [ERep M],
      getE (fun x : R => -x) ⟶ₑ getE (fun x : MonoidAlgebra R M => -x)) := by
  eff_intro' R M x
  eff_rep
  rw [MonoidAlgebra.coeff_neg]
  eff

@[effect] theorem can_enum :
    Can (AMA R M, enumerate R ⟶ₑ enumerate M ⟶ₑ enumerate (MonoidAlgebra R M)) := by
  eff_intro' R M
  eff_enum MonoidAlgebra.ofCoeff
  · exact fun x => ⟨_, ofCoeff_coeff x⟩
  · eff
  · eff

@[effect] theorem can_semiEq :
    Can (AMA R M, addOps R ⟶ₑ semiEqE R ⟶ₑ semiEqE M ⟶ₑ semiEqE (MonoidAlgebra R M)) := by
  eff_intro' R M x y
  rw [← MonoidAlgebra.coeff_injective.eq_iff]
  eff

@[effect] theorem can_decEq :
    Can (AMA R M, addOps R ⟶ₑ decEqE R ⟶ₑ decEqE M ⟶ₑ decEqE (MonoidAlgebra R M)) := by
  eff_intro' R M x y
  rw [← MonoidAlgebra.coeff_injective.eq_iff]
  eff

@[effect] theorem can_map :
    Can (AMA R M, ALL (S : Type*) [Semiring S] [ERep S],
      getE (@MonoidAlgebra.map R S M _ _)) := by
  eff_intro' R M S f x
  eff_rep
  eff_change getE (Finsupp.mapRange.addMonoidHom f x.coeff)
  eff

@[effect] theorem can_mapRingHom :
    Can (AMA R M, ALL (S : Type*) [Semiring S] [ERep S] [Monoid M],
      getE (@MonoidAlgebra.mapRingHom R S M _ _ _)) := by
  eff_intro' R M S f x
  eff_change getE (MonoidAlgebra.map f.toAddMonoidHom x)
  eff

@[effect] theorem can_mapDomain :
    Can (AMA R M, ALL (N : Type*) [ERep N], getE (@MonoidAlgebra.mapDomain R M N _)) := by
  eff_intro' R M N f x
  eff_rep
  rw [MonoidAlgebra.coeff_mapDomain]
  eff

/-- Compute an additive map out of a monoid algebra. -/
theorem can_liftAdd :
    Can (AMA R M, ALL (N : Type*) [AddMonoid N] [ERep N]
      (f : MonoidAlgebra R M → N) (_ : f 0 = 0) (_ : ∀ x y, f (x + y) = f x + f y),
      addOps N ⟶ₑ
      (INPUT m r, getE (f (MonoidAlgebra.single m r))) ⟶ₑ
      getE f) := by
  eff_intro' R M N f z add
  eff_intro x
  rw [← ofCoeff_coeff x]
  eff_apply Vector.finsupp_lift M R N (fun x => f (MonoidAlgebra.ofCoeff x)) _ _ x.coeff
  · exact z
  · exact fun _ _ => add _ _
  · eff
  · eff_change (INPUT m r, getE (f (MonoidAlgebra.single m r)))
    eff
  · eff

@[effect] theorem can_mul :
    Can (AMA R M, ALL [Mul M],
      getE (fun r s : R => r * s) ⟶ₑ getE (fun x y : M => x * y) ⟶ₑ
      getE (fun x y : MonoidAlgebra R M => x * y)) := by
  eff_intro' R M x
  eff_apply can_liftAdd
  · simp
  · exact mul_add _
  · eff
  · eff_intro m r
    eff_apply can_liftAdd R M _ (· * _) _ _ x
    · simp
    · exact fun _ _ => add_mul ..
    · eff
    · simp only [single_mul_single]
      eff
    · eff

@[effect] theorem can_algebraMap :
    Can (AMA R M, ALL [Monoid M] (S : Type*) [CommSemiring S] [Algebra S R] [ERep S],
      getE (1 : M) ⟶ₑ getE (algebraMap S R) ⟶ₑ
      getE (algebraMap S (MonoidAlgebra R M))) := by
  eff_intro' R M S s
  eff_change getE (MonoidAlgebra.single (1 : M) (algebraMap S R s))
  eff

open scoped AlgebraMonoidAlgebra in
@[effect] theorem can_algebraMap' :
    Can (ALL (R : Type*) (S : Type*) (M : Type*) [CommSemiring R] [CommSemiring S]
      [CommMonoid M] [Algebra R S] [ERep R] [ERep S] [ERep M],
      getE (algebraMap R S) ⟶ₑ
      getE (algebraMap (MonoidAlgebra R M) (MonoidAlgebra S M))) := by
  simp only [MonoidAlgebra.algebraMap_def]
  eff

end MulMA

end OAI.NumberTheory.Transcendence.Effective
