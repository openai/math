module

public import OAI.NumberTheory.Transcendence.Eff.VectorMap
public import OAI.NumberTheory.Transcendence.Eff.RingEquiv

/-! # Effective algebra homomorphisms

`AlgHom`: represented by the underlying function;
`AlgEquiv`: function and its inverse.

Rules as for linear maps etc.: give bundled maps in automation lemmas;
the coercion is automated from the bundled map.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
  [Algebra R A] [Algebra R B]

instance repAlgHom [ERep A] [ERep B] : ERep (A →ₐ[R] B) :=
  .via fun f => ⇑f

instance repAlgEquiv [ERep A] [ERep B] : ERep (A ≃ₐ[R] B) :=
  .via fun f => (⇑f, ⇑f.symm)

local macro "ALGS " r:ident xs:(ppSpace ident)+ ", " b:term : term => do
  let mut t := b
  for x in xs.reverse do
    let y : Lean.Ident := ⟨x.raw⟩
    t ← `(ALL ($y:ident : Type*) [Semiring $y] [Algebra $r $y] [ERep $y], $t)
  `(ALL ($r:ident : Type*) [CommSemiring $r], $t)

@[effect] theorem can_ringHomClass_coe :
    Can (ALL (A : Type*) (B : Type*) [NonAssocSemiring A] [NonAssocSemiring B]
      [ERep A] [ERep B] (F : Type*) [FunLike F A B] [RingHomClass F A B] (f : F),
      getE ⇑f ⟶ₑ getE (RingHomClass.toRingHom f)) := by
  eff_intro' A B F f +h
  eff_apply h

@[effect] theorem can_semilinearMapClass_coe :
    Can (ALL (R : Type*) (S : Type*) (M : Type*) (N : Type*)
      [Semiring R] [Semiring S] [AddCommMonoid M] [AddCommMonoid N]
      [Module R M] [Module S N] [ERep M] [ERep N]
      (σ : R →+* S) (F : Type*) [FunLike F M N] [SemilinearMapClass F σ M N] (f : F),
      getE ⇑f ⟶ₑ getE (LinearMap.ofClass f)) := by
  eff_intro' R S M N σ F f +h
  eff_apply h

@[effect] theorem can_algHomClass_coe :
    Can (ALGS R A B,
      ALL (F : Type*) [FunLike F A B] [AlgHomClass F R A B] (f : F),
      getE ⇑f ⟶ₑ getE (AlgHom.ofClass f)) := by
  eff_intro' R A B F f +h
  eff_apply h

@[effect low] theorem can_algHom_coe :
    Can (ALGS R A B, INPUT f : A →ₐ[R] B, getE ⇑f) := by
  eff_intro' R A B (f,h)
  eff_apply h

@[effect] theorem can_algHom_toRingHom :
    Can (ALGS R A B, getE (@AlgHom.toRingHom R A B _ _ _ _ _)) := by
  eff_intro' R A B (f,h)
  eff_apply h

@[effect] theorem can_algHom_toLinearMap :
    Can (ALGS R A B, getE (@AlgHom.toLinearMap R A B _ _ _ _ _)) := by
  eff_intro' R A B (f,h)
  eff_apply h

@[effect] theorem can_algHom_id :
    Can (ALGS R A, getE (AlgHom.id R A)) := by
  eff_intro' R A (x,h)
  eff_apply h

@[effect] theorem can_algHom_comp :
    Can (ALGS R A B C, getE (@AlgHom.comp R A B C _ _ _ _ _ _ _)) := by
  eff_intro' R A B C g f x
  eff_change getE (g (f x))
  eff

@[effect] theorem can_algHom_fst :
    Can (ALGS R A B, getE (AlgHom.fst R A B)) := by
  eff_intro' R A B x
  eff_change getE x.1
  eff

@[effect] theorem can_algHom_snd :
    Can (ALGS R A B, getE (AlgHom.snd R A B)) := by
  eff_intro' R A B x
  eff_change getE x.2
  eff

@[effect] theorem can_algHom_prod :
    Can (ALGS R A B C, getE (@AlgHom.prod R A B C _ _ _ _ _ _ _)) := by
  eff_intro' R A B C f g x
  eff_change getE (f x, g x)
  eff

@[effect] theorem can_algHom_mk :
    Can (ALGS R A B, getE (@AlgHom.mk R A B _ _ _ _ _)) := by
  eff_intro' R A B (f,h) _
  eff_apply h

@[effect] theorem can_algHom_ofLinearMap :
    Can (ALGS R A B, getE (@AlgHom.ofLinearMap R A B _ _ _ _ _)) := by
  eff_intro' R A B (f,h) _ _
  eff_apply h

@[effect] theorem can_algHom_codRestrict :
    Can (ALGS R A B,
      ALL S : Subalgebra R B, INPUT f : A →ₐ[R] B, ALL hf, getE (f.codRestrict S hf)) := by
  eff_intro' R A B S (f,h) hf
  eff_apply h

@[effect] theorem can_algHom_rangeRestrict :
    Can (ALGS R A B, getE (@AlgHom.rangeRestrict R A B _ _ _ _ _)) := by
  eff_intro' R A B (f,h)
  eff_apply h

@[effect] theorem can_algHom_restrictScalars :
    Can (ALGS R A B, ALL (S : Type*) [CommSemiring S] [Algebra S R]
        [Algebra S A] [Algebra S B] [IsScalarTower S R A] [IsScalarTower S R B],
      INPUT f : A →ₐ[R] B, getE (f.restrictScalars S)) := by
  eff_intro' R A B S (f,h)
  eff_apply h

@[effect] theorem can_algHom_subalgebra_val :
    Can (ALGS R A, ALL S : Subalgebra R A, getE S.val) := by
  eff_intro' R A S (x,h)
  eff_apply h

@[effect] theorem can_algHom_subalgebra_inclusion :
    Can (ALGS R A, ALL (S T : Subalgebra R A) (h : S ≤ T), getE (Subalgebra.inclusion h)) := by
  eff_intro' R A S T le (x,h)
  eff_apply h

@[effect] theorem can_algHom_ofId :
    Can (ALGS R A, ALL [ERep R], getE (algebraMap R A) ⟶ₑ getE (Algebra.ofId R A)) := by
  eff_intro' R A +h
  eff_apply h

@[effect] theorem can_algHom_pi :
    Can (ALGS R A, ALL (ι : Type*) [ERep ι] (B : ι → Type*)
        [∀ i, Semiring (B i)] [∀ i, Algebra R (B i)] [∀ i, ERep (B i)],
      INPUT g : ∀ i, A →ₐ[R] B i, getE (AlgHom.pi g)) := by
  eff_intro' R A ι B g x i
  eff_change getE (g i x)
  eff

@[effect] theorem can_algHom_tower :
    Can (ALGS R A, ALL (S : Type*) [CommSemiring S] [ERep S]
        [Algebra R S] [Algebra S A] [IsScalarTower R S A],
      getE (algebraMap S A) ⟶ₑ getE (IsScalarTower.toAlgHom R S A)) := by
  eff_intro' R A S +h
  eff_apply h

@[effect] theorem can_algHom_one :
    Can (ALGS R A, getE (1 : A →ₐ[R] A)) := by
  eff_intro' R A
  eff_change getE (AlgHom.id R A)
  eff

@[effect] theorem can_algHom_mul :
    Can (ALGS R A, getE (fun f g : A →ₐ[R] A => f * g)) := by
  eff_intro' R A f g
  eff_change getE (f.comp g)
  eff

@[effect] theorem can_evalAlgHom :
    Can (ALL (R : Type*) [CommSemiring R] (ι : Type*) [ERep ι] (A : ι → Type*)
      [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] [∀ i, ERep (A i)],
      getE (Pi.evalAlgHom R A)) := by
  eff_intro' R ι A i x
  eff_change getE (x i)
  eff

@[effect low] theorem can_algEquiv_coe :
    Can (ALGS R A B, INPUT f : A ≃ₐ[R] B, getE ⇑f) := by
  eff_intro' R A B (f,h)
  eff_apply h eff_fst

@[effect] theorem can_algEquiv_toRingEquiv :
    Can (ALGS R A B, getE (@AlgEquiv.toRingEquiv R A B _ _ _ _ _)) := by
  eff_intro' R A B (f,h)
  eff_apply h

@[effect] theorem can_algEquiv_toLinearEquiv :
    Can (ALGS R A B, getE (@AlgEquiv.toLinearEquiv R A B _ _ _ _ _)) := by
  eff_intro' R A B (f,h)
  eff_apply h

@[effect] theorem can_algEquiv_toEquiv :
    Can (ALGS R A B, getE (@AlgEquiv.toEquiv R A B _ _ _ _ _)) := by
  eff_intro' R A B (f,h)
  eff_apply h

@[effect] theorem can_algEquiv_toAlgHom :
    Can (ALGS R A B, getE (@AlgEquiv.toAlgHom R A B _ _ _ _ _)) := by
  eff_intro' R A B (f,h)
  eff_apply h eff_fst

@[effect] theorem can_algEquiv_symm :
    Can (ALGS R A B, getE (@AlgEquiv.symm R A B _ _ _ _ _)) := by
  eff_intro' R A B (f,h)
  eff_split
  · eff_apply h eff_snd
  · eff_apply h eff_fst

@[effect] theorem can_algEquiv_ofAlgHom :
    Can (ALGS R A B, getE (@AlgEquiv.ofAlgHom R A B _ _ _ _ _)) := by
  eff_intro' R A B (f,h) (g,g') _ _
  eff_split
  · eff_apply h
  · eff_apply g'

@[effect] theorem can_algEquiv_refl :
    Can (ALGS R A, getE (@AlgEquiv.refl R A _ _ _)) := by
  eff_intro' R A
  eff_change getE (Equiv.refl A)
  eff

@[effect] theorem can_algEquiv_trans :
    Can (ALGS R A B C, getE (@AlgEquiv.trans R A B C _ _ _ _ _ _ _)) := by
  eff_intro' R A B C f g
  eff_change getE (f.toEquiv.trans g.toEquiv)
  eff

theorem can_algEquiv_of_coe :
    Can (ALGS R A B,
      ALL f : A ≃ₐ[R] B,
      enumerate A ⟶ₑ semiEqE B ⟶ₑ getE ⇑f ⟶ₑ getE f) := by
  eff_intro' R A B f eff_stop
  eff_apply can_equiv_of_coe A B f.toEquiv eff_stop

@[effect] theorem can_algEquiv_ofBijective :
    Can (ALGS R A B,
      enumerate A ⟶ₑ semiEqE B ⟶ₑ getE (@AlgEquiv.ofBijective R A B _ _ _ _ _)) := by
  eff_intro' R A B f h
  eff_apply can_algEquiv_of_coe
  · eff
  · eff
  · eff_change getE ⇑f
    eff

@[effect] theorem can_algEquiv_restrictScalars :
    Can (ALGS R A B, ALL (S : Type*) [CommSemiring S] [Algebra S R]
        [Algebra S A] [Algebra S B] [IsScalarTower S R A] [IsScalarTower S R B],
      INPUT f : A ≃ₐ[R] B, getE (f.restrictScalars S)) := by
  eff_intro' R A B S (f,h)
  eff_apply h

@[effect] theorem can_algEquiv_one :
    Can (ALGS R A, getE (1 : A ≃ₐ[R] A)) := by
  eff_intro' R A
  eff_change getE (Equiv.refl A)
  eff

@[effect] theorem can_algEquiv_mul :
    Can (ALGS R A, getE (fun f g : A ≃ₐ[R] A => f * g)) := by
  eff_intro' R A f g
  eff_change getE (g.trans f)
  eff

@[effect] theorem can_algEquiv_inv :
    Can (ALGS R A, getE (fun f : A ≃ₐ[R] A => f⁻¹)) := by
  eff_intro' R A f
  eff_change getE f.symm
  eff

end OAI.NumberTheory.Transcendence.Effective
