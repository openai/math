module

public import OAI.NumberTheory.Transcendence.Eff.AlgOps
public import OAI.NumberTheory.Transcendence.Eff.MoreTools
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Prod

/-!
# Effective operations on additive maps and linear maps

Elimination-oriented automation; to produce a bundled additive or linear
map, give the algorithm for its evaluation (use `eff_intro`). To produce an
equivalence, give algorithms in both directions (use `eff_split`).
When stating automation rules, prefer bundled conclusions.

Linear map and equivalence evaluation rules here cover semilinear
maps; most operations are just for linear maps (over general semirings).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Vector

open Function


section Add

local macro "MON " x:ident* ", " b:term : term =>
  x.foldrM (fun M r => `(ALL ($M:ident : Type*) [AddCommMonoid $M] [ERep $M], $r)) b

@[effect low] theorem add_coe :
    Can (MON M N, INPUT f : M →+ N, getE ⇑f) := by
  eff_intro' M N (f,h)
  eff_apply h

@[effect] theorem add_id :
    Can (MON M, getE (AddMonoidHom.id M)) := by
  eff_intro' M x
  eff_change getE x
  eff

@[effect] theorem add_comp :
    Can (MON M N P, INPUT (f : M →+ N) (g : N →+ P), getE (g.comp f)) := by
  eff_intro' M N P f g x
  eff_change getE (g (f x))
  eff

@[effect] theorem add_zero :
    Can (MON M N, getE (0 : N) ⟶ₑ getE (0 : M →+ N)) := by
  eff_intro' M N x
  eff_change getE (0 : N)
  eff

@[effect] theorem add_add :
    Can (MON M N, getE (fun x y : N => x + y) ⟶ₑ getE (fun f g : M →+ N => f + g)) := by
  eff_intro' M N f g x
  eff_change getE (f x + g x)
  eff

@[effect] theorem add_neg :
    Can (MON M, ALL (N : Type*) [AddCommGroup N] [ERep N],
      getE (fun x : N => -x) ⟶ₑ getE (fun f : M →+ N => -f)) := by
  eff_intro' M N f x
  eff_change getE (-f x)
  eff

@[effect] theorem add_smul :
    Can (MON M N, ALL (S : Type*) [DistribSMul S N] [ERep S],
      smulOps S N ⟶ₑ smulOps S (M →+ N)) := by
  eff_intro' M N S c f x
  eff_change getE (c • f x)
  eff

@[effect] theorem add_fst :
    Can (MON M N, getE (AddMonoidHom.fst M N)) := by
  eff_intro' M N x
  eff_change getE x.1
  eff

@[effect] theorem add_snd :
    Can (MON M N, getE (AddMonoidHom.snd M N)) := by
  eff_intro' M N x
  eff_change getE x.2
  eff

@[effect] theorem add_prod :
    Can (MON M N P, INPUT (f : M →+ N) (g : M →+ P), getE (f.prod g)) := by
  eff_intro' M N P f g x
  eff_change getE (f x, g x)
  eff

@[effect] theorem add_coprod :
    Can (MON M N P, getE (fun x y : P => x + y) ⟶ₑ
      INPUT (f : M →+ P) (g : N →+ P), getE (f.coprod g)) := by
  eff_intro' M N P f g x
  eff_change getE (f x.1 + g x.2)
  eff

@[effect] theorem add_pi :
    Can (MON M, ALL (ι : Type*) [ERep ι] (N : ι → Type*)
        [∀ i, AddCommMonoid (N i)] [∀ i, ERep (N i)],
      INPUT f : ∀ i, M →+ N i, getE (AddMonoidHom.pi f)) := by
  eff_intro' M ι N f x i
  eff_change getE (f i x)
  eff

@[effect] theorem addEquiv_equiv :
    Can (MON M N, INPUT e : M ≃+ N, getE e.toEquiv) := by
  eff_intro' M N (e,h)
  eff_apply h

@[effect low] theorem addEquiv_coe :
    Can (MON M N, INPUT e : M ≃+ N, getE ⇑e) := by
  eff_intro' M N e
  eff_change getE ⇑e.toEquiv
  eff

@[effect] theorem addEquiv_toHom :
    Can (MON M N, INPUT e : M ≃+ N, getE e.toAddMonoidHom) := by
  eff_intro' M N e
  eff_change getE ⇑e
  eff

@[effect] theorem addEquiv_symm :
    Can (MON M N, INPUT e : M ≃+ N, getE e.symm) := by
  eff_intro' M N e
  eff_change getE e.toEquiv.symm
  eff

theorem addEquiv_of_coe :
    Can (MON M N, ALL e : M ≃+ N,
      enumerate M ⟶ₑ semiEqE N ⟶ₑ getE ⇑e ⟶ₑ getE e) := by
  eff_intro' M N e +_ +_ +h
  eff_apply can_equiv_of_coe M N e.toEquiv
  · eff
  · eff
  · eff_apply h

@[effect] theorem addEquiv_ofBijective :
    Can (MON M N, enumerate M ⟶ₑ semiEqE N ⟶ₑ
      INPUT f : M →+ N, ALL h : Bijective f, getE (AddEquiv.ofBijective f h)) := by
  eff_intro' M N f h
  eff_apply addEquiv_of_coe
  · eff
  · eff
  · eff_change getE ⇑f
    eff

@[effect] theorem addEquiv_refl :
    Can (MON M, getE (AddEquiv.refl M)) := by
  eff_intro' M
  eff_change getE (Equiv.refl M)
  eff

@[effect] theorem addEquiv_trans :
    Can (MON M N P, INPUT (e : M ≃+ N) (f : N ≃+ P), getE (e.trans f)) := by
  eff_intro' M N P e f
  eff_change getE (e.toEquiv.trans f.toEquiv)
  eff

@[effect] theorem add_Class_coe :
    Can (MON M N, ALL (F : Type*) [FunLike F M N] [AddMonoidHomClass F M N] (f : F),
      getE ⇑f ⟶ₑ getE (f : M →+ N)) := by
  eff_intro' M N F f +h
  eff_apply h

@[effect] theorem add_toNatLinearMap :
    Can (MON M N, INPUT f : M →+ N, getE f.toNatLinearMap) := by
  eff_intro' M N (f,h)
  eff_apply h

@[effect] theorem add_toIntLinearMap :
    Can (ALL (M : Type*) (N : Type*) [AddCommGroup M] [AddCommGroup N] [ERep M] [ERep N],
      INPUT f : M →+ N, getE f.toIntLinearMap) := by
  eff_intro' M N (f,h)
  eff_apply h

end Add

section Linear

local macro "MODL " R:ident x:ident* ", " b:term : term =>
  x.foldrM (fun M r =>
    `(ALL ($M:ident : Type*) [AddCommMonoid $M] [ERep $M] [Module $R $M], $r)) b

local macro "MOD " R:ident x:ident* ", " b:term : term =>
  `(ALL ($R:ident : Type*) [Semiring $R], MODL $R $x* , $b)

local macro "BIMOD " R:ident S:ident M:ident N:ident f:ident g:ident ", " b:term : term =>
  `(MOD $R $M, MOD $S $N,
    ALL ($f:ident : $R →+* $S) ($g:ident : $S →+* $R)
      [RingHomInvPair $f $g] [RingHomInvPair $g $f], $b)

@[effect low] theorem linear_coe :
    Can (MOD R M, MOD S N, ALL σ : R →+* S, INPUT f : M →ₛₗ[σ] N, getE ⇑f) := by
  eff_intro' R M S N σ (f,h)
  eff_apply h

@[effect] theorem linear_addMonoidHom :
    Can (MOD R M, MOD S N, ALL σ : R →+* S,
      INPUT f : M →ₛₗ[σ] N, getE f.toAddMonoidHom) := by
  eff_intro' R M S N σ (f,h)
  eff_apply h

@[effect] theorem linear_id :
    Can (MOD R M, getE (LinearMap.id : M →ₗ[R] M)) := by
  eff_intro' R M x
  eff_change getE x
  eff

@[effect] theorem linear_comp :
    Can (MOD R M N P, INPUT (f : M →ₗ[R] N) (g : N →ₗ[R] P), getE (g.comp f)) := by
  eff_intro' R M N P f g x
  eff_change getE (g (f x))
  eff

@[effect] theorem linear_zero :
    Can (MOD R M N, getE (0 : N) ⟶ₑ getE (0 : M →ₗ[R] N)) := by
  eff_intro' R M N x
  eff_change getE (0 : N)
  eff

@[effect] theorem linear_add :
    Can (MOD R M N, getE (fun x y : N => x + y) ⟶ₑ getE (fun f g : M →ₗ[R] N => f + g)) := by
  eff_intro' R M N f g x
  eff_change getE (f x + g x)
  eff

@[effect] theorem linear_neg :
    Can (MOD R M, ALL (N : Type*) [AddCommGroup N] [Module R N] [ERep N],
      getE (fun x : N => -x) ⟶ₑ getE (fun f : M →ₗ[R] N => -f)) := by
  eff_intro' R M N f x
  eff_change getE (-f x)
  eff

@[effect] theorem linear_smul :
    Can (MOD R M N, ALL (S : Type*) [DistribSMul S N] [SMulCommClass R S N] [ERep S],
      smulOps S N ⟶ₑ smulOps S (M →ₗ[R] N)) := by
  eff_intro' R M N S c f x
  eff_change getE (c • f x)
  eff

@[effect] theorem linear_mul :
    Can (MOD R M, getE (fun f g : Module.End R M => f * g)) := by
  eff_intro' R M f g
  eff_change getE (f.comp g)
  eff

@[effect] theorem linear_one :
    Can (MOD R M, getE (1 : Module.End R M)) := by
  eff_intro' R M
  eff_change getE (LinearMap.id : M →ₗ[R] M)
  eff

@[effect] theorem linear_fst :
    Can (MOD R M N, getE (LinearMap.fst R M N)) := by
  eff_intro' R M N x
  eff_change getE x.1
  eff

@[effect] theorem linear_snd :
    Can (MOD R M N, getE (LinearMap.snd R M N)) := by
  eff_intro' R M N x
  eff_change getE x.2
  eff

@[effect] theorem linear_prod :
    Can (MOD R M N P, INPUT (f : M →ₗ[R] N) (g : M →ₗ[R] P), getE (f.prod g)) := by
  eff_intro' R M N P f g x
  eff_change getE (f x, g x)
  eff

@[effect] theorem linear_coprod :
    Can (MOD R M N P, getE (fun x y : P => x + y) ⟶ₑ
      INPUT (f : M →ₗ[R] P) (g : N →ₗ[R] P), getE (f.coprod g)) := by
  eff_intro' R M N P f g x
  eff_change getE (f x.1 + g x.2)
  eff

@[effect] theorem linear_pi :
    Can (MOD R M, ALL (ι : Type*) [ERep ι] (N : ι → Type*)
        [∀ i, AddCommMonoid (N i)] [∀ i, ERep (N i)] [∀ i, Module R (N i)],
      INPUT f : ∀ i, M →ₗ[R] N i, getE (LinearMap.pi f)) := by
  eff_intro' R M ι N f x i
  eff_change getE (f i x)
  eff

@[effect] theorem linearEquiv_equiv :
    Can (BIMOD R S M N σ τ, INPUT e : M ≃ₛₗ[σ] N, getE e.toEquiv) := by
  eff_intro' R M S N σ τ (e,h)
  eff_apply h

@[effect low] theorem linearEquiv_coe :
    Can (BIMOD R S M N σ τ, INPUT e : M ≃ₛₗ[σ] N, getE ⇑e) := by
  eff_intro' R M S N σ τ e
  eff_change getE ⇑e.toEquiv
  eff

@[effect] theorem linearEquiv_toHom :
    Can (BIMOD R S M N σ τ, INPUT e : M ≃ₛₗ[σ] N, getE e.toLinearMap) := by
  eff_intro' R M S N σ τ e
  eff_change getE ⇑e
  eff

@[effect] theorem linearEquiv_symm :
    Can (BIMOD R S M N σ τ, INPUT e : M ≃ₛₗ[σ] N, getE e.symm) := by
  eff_intro' R M S N σ τ e
  eff_change getE e.toEquiv.symm
  eff

theorem linearEquiv_of_coe :
    Can (BIMOD R S M N σ τ, ALL e : M ≃ₛₗ[σ] N,
      enumerate M ⟶ₑ semiEqE N ⟶ₑ getE ⇑e ⟶ₑ getE e) := by
  eff_intro' R M S N σ τ e +_ +_ +h
  eff_apply can_equiv_of_coe M N e.toEquiv
  · eff
  · eff
  · eff_apply h

@[effect] theorem linearEquiv_ofBijective :
    Can (BIMOD R S M N σ τ, enumerate M ⟶ₑ semiEqE N ⟶ₑ
      INPUT f : M →ₛₗ[σ] N, ALL h : Bijective f, getE (LinearEquiv.ofBijective f h)) := by
  eff_intro' R M S N σ τ f h
  eff_apply linearEquiv_of_coe
  · eff
  · eff
  · eff_change getE ⇑f
    eff

@[effect] theorem linearEquiv_refl :
    Can (MOD R M, getE (LinearEquiv.refl R M)) := by
  eff_intro' R M
  eff_change getE (Equiv.refl M)
  eff

@[effect] theorem linearEquiv_trans :
    Can (MOD R M N P, INPUT (e : M ≃ₗ[R] N) (f : N ≃ₗ[R] P), getE (e.trans f)) := by
  eff_intro' R M N P e f
  eff_change getE (e.toEquiv.trans f.toEquiv)
  eff

@[effect] theorem linearEquiv_addEquiv :
    Can (BIMOD R S M N σ τ,
      INPUT e : M ≃ₛₗ[σ] N, getE e.toAddEquiv) := by
  eff_intro' R M S N σ τ (e,h)
  eff_apply h

@[effect] theorem linearEquiv_ofLinear :
    Can (BIMOD R S M N σ τ,
      INPUT (f : M →ₛₗ[σ] N) (g : N →ₛₗ[τ] M), ALL u v,
      getE (LinearEquiv.ofLinearMap (re₁₂ := inferInstance) (re₂₁ := inferInstance) f g u v)) := by
  eff_intro' R M S N σ τ (f,h) (g,h') u v
  eff_split
  · eff_apply h
  · eff_apply h'

@[effect] theorem linear_inl :
    Can (MOD R M N, getE (0 : N) ⟶ₑ getE (LinearMap.inl R M N)) := by
  eff_intro' R M N x
  eff_change getE (x, (0 : N))
  eff

@[effect] theorem linear_inr :
    Can (MOD R M N, getE (0 : M) ⟶ₑ getE (LinearMap.inr R M N)) := by
  eff_intro' R M N x
  eff_change getE ((0 : M), x)
  eff

@[effect] theorem linear_single :
    Can (MOD R, ALL (ι : Type*) [ERep ι] [DecidableEq ι] (M : ι → Type*)
        [∀ i, AddCommMonoid (M i)] [∀ i, ERep (M i)] [∀ i, Module R (M i)],
      decEqE ι ⟶ₑ (INPUT i, getE (0 : M i)) ⟶ₑ getE (LinearMap.single R M)) := by
  eff_intro' R ι M i x
  eff_change getE (Pi.single i x)
  eff

@[effect] theorem linear_proj :
    Can (MOD R, ALL (ι : Type*) [ERep ι] (M : ι → Type*)
        [∀ i, AddCommMonoid (M i)] [∀ i, ERep (M i)] [∀ i, Module R (M i)],
      getE (LinearMap.proj (R := R) (φ := M))) := by
  eff_intro' R ι M i x
  eff_change getE (x i)
  eff

@[effect] theorem linear_subtype :
    Can (MOD R M, ALL p : Submodule R M, getE p.subtype) := by
  eff_intro' R M p x
  eff_change getE x.val
  eff

@[effect] theorem linear_inclusion :
    Can (MOD R M, ALL (p q : Submodule R M) (h : p ≤ q),
      getE (Submodule.inclusion h)) := by
  eff_intro' R M p q h x
  eff_change getE x.val
  eff

@[effect] theorem linear_domRestrict :
    Can (MOD R M, MOD S N, ALL (σ : R →+* S) (p : Submodule R M),
      INPUT f : M →ₛₗ[σ] N, getE (f.domRestrict p)) := by
  eff_intro' R M S N σ p f x
  eff_change getE (f x.val)
  eff

@[effect] theorem linear_codRestrict :
    Can (MOD R M, MOD S N, ALL (σ : R →+* S) (q : Submodule S N),
      INPUT f : M →ₛₗ[σ] N, ALL h, getE (f.codRestrict q h)) := by
  eff_intro' R M S N σ q f h x
  eff_change getE (f x)
  eff

@[effect] theorem linear_rangeRestrict :
    Can (MOD R M, MOD S N, ALL (σ : R →+* S) [RingHomSurjective σ],
      INPUT f : M →ₛₗ[σ] N, getE f.rangeRestrict) := by
  eff_intro' R M S N σ f x
  eff_change getE (f x)
  eff

@[effect] theorem linear_restrict :
    Can (MOD R M, MOD S N,
      ALL (σ : R →+* S) (p : Submodule R M) (q : Submodule S N),
      INPUT f : M →ₛₗ[σ] N, ALL h : ∀ x ∈ p, f x ∈ q, getE (f.restrict h)) := by
  eff_intro' R M S N σ p q f h x
  eff_change getE (f x.val)
  eff

@[effect] theorem linear_restrictScalars :
    Can (MOD R M N, MOD S, ALL [Module S M] [Module S N]
        [LinearMap.CompatibleSMul M N S R],
      INPUT f : M →ₗ[R] N, getE (f.restrictScalars S)) := by
  eff_intro' R M N S (f,h)
  eff_apply h

@[effect] theorem linear_smulRight :
    Can (MOD R M N, MOD S,
      ALL [ERep S] [Module R S] [Module S N] [IsScalarTower R S N],
      smulOps S N ⟶ₑ INPUT (f : M →ₗ[R] S) (x : N), getE (f.smulRight x)) := by
  eff_intro' R M N S f x y
  eff_change getE (f y • x)
  eff

@[effect] theorem linear_toSpanSingleton :
    Can (MOD R M, ALL [ERep R], smulOps R M ⟶ₑ getE (LinearMap.toSpanSingleton R M)) := by
  eff_intro' R M x c
  eff_change getE (c • x)
  eff

@[effect] theorem linear_lsmul :
    Can (ALL (R : Type*) [CommSemiring R] [ERep R], MODL R M,
      smulOps R M ⟶ₑ getE (LinearMap.lsmul R M)) := by
  eff_intro' R M c x
  eff_change getE (c • x)
  eff

@[effect] theorem linear_flip :
    Can (ALL (R : Type*) [CommSemiring R], MODL R M N P,
      INPUT f : M →ₗ[R] N →ₗ[R] P, getE f.flip) := by
  eff_intro' R M N P f y x
  eff_change getE (f x y)
  eff

/-! Coercion tests -/

example :
    Can (MOD R M, INPUT e : M ≃ₗ[R] M, getE (e : M →ₗ[R] M)) := by
  eff

example :
    Can (MOD R M, INPUT e : M ≃ₗ[R] M,
      getE e.symm.toLinearMap ∧ₑ getE (fun x => e x)) := by
  eff

example :
    Can (MOD R M, INPUT f : M →ₗ[R] M, getE (f : M →+ M)) := by
  eff

example :
    Can (ALL (R : Type*) [CommRing R] [ERep R], ringOps R ⟶ₑ
      moduleOps R (R →ₗ[R] R) ∧ₑ ringOps (Module.End R R)) := by
  eff

end Linear
end OAI.NumberTheory.Transcendence.Effective.Vector
