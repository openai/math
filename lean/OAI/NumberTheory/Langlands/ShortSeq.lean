module

public import OAI.NumberTheory.Langlands.HasRankExact
import Mathlib.LinearAlgebra.LeftExact

/-!
# Pointwise short exactness

`ShortSeq`: unbundled-functions-level bookkeeping.
Also `LeftSplit`, and base change criterion.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

/-- Injective, exact and surjective. -/
structure ShortSeq {M N P : Type*} [Zero P] (f : M → N) (g : N → P) : Prop where
  inj : Function.Injective f
  exact : Function.Exact f g
  surj : Function.Surjective g

variable {R M N P Q : Type} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

/-- Left inverse exists. -/
def LeftSplit (f : M →ₗ[R] N) : Prop := ∃ p : N →ₗ[R] M, ∀ x, p (f x) = x

variable {f : M →ₗ[R] N} {g : N →ₗ[R] P}

lemma LeftSplit.injective (hf : LeftSplit f) : Function.Injective f := by
  obtain ⟨p, hp⟩ := hf
  exact Function.LeftInverse.injective hp

lemma LeftSplit.comp (hg : LeftSplit g) (hf : LeftSplit f) : LeftSplit (g.comp f) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p.comp q, fun x => (congrArg p (hq _)).trans (hp x)⟩

lemma LeftSplit.of_subsingleton [Subsingleton M] : LeftSplit f :=
  ⟨0, fun _ => Subsingleton.elim ..⟩

namespace ShortSeq

lemma hasRank {m p : ℕ} (h : ShortSeq f g)
    (hm : HasRank R M m) (hp : HasRank R P p) :
    HasRank R N (m+p) :=
  hm.of_exact hp h.exact h.inj h.surj

lemma leftSplit [Module.Projective R P] (h : ShortSeq f g) : LeftSplit f := by
  obtain ⟨l, hl⟩ := ((h.exact.split_tfae h.inj h.surj).out 1 2).mp
    (Module.projective_lifting_property g LinearMap.id h.surj)
  exact ⟨l, fun x => DFunLike.congr_fun hl x⟩

variable (Q)
variable [Module.Projective R P]

lemma precomp (h : ShortSeq f g) :
    ShortSeq (fun u : P →ₗ[R] Q => u.comp g) (fun u => u.comp f) where
  inj := by
    intro u v heq
    refine LinearMap.ext (fun x => ?_)
    obtain ⟨x, rfl⟩ := h.surj x
    exact DFunLike.congr_fun heq x
  exact := LinearMap.exact_lcomp_of_exact_of_surjective Q h.exact h.surj
  surj u := by
    obtain ⟨l, hl⟩ := h.leftSplit
    exact ⟨u.comp l, LinearMap.ext (fun x => congrArg u (hl x))⟩

lemma postcomp (h : ShortSeq f g) :
    ShortSeq (fun u : Q →ₗ[R] M => f.comp u) (fun u => g.comp u) where
  inj _ _ e := LinearMap.ext fun x => h.inj (DFunLike.congr_fun e x)
  exact := by
    obtain ⟨l, hl⟩ := h.leftSplit
    intro u
    constructor
    · intro hu
      refine ⟨l.comp u, LinearMap.ext fun x => ?_⟩
      obtain ⟨y, hy⟩ := (h.exact (u x)).mp (DFunLike.congr_fun hu x)
      change f (l (u x)) = _
      rw [← hy, hl]
    · rintro ⟨v, rfl⟩
      exact LinearMap.ext (fun x => (h.exact _).mpr ⟨v x, rfl⟩)
  surj u := by
    obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id h.surj
    exact ⟨s.comp u, LinearMap.ext (fun x => DFunLike.congr_fun hs (u x))⟩

variable {Q}

lemma leftSplit_middle (h : ShortSeq f g) {i : N →ₗ[R] Q}
    (hl : LeftSplit (i.comp f)) (k : Q →ₗ[R] P) (hk : ∀ x, k (i x) = g x) :
    LeftSplit i := by
  obtain ⟨l, hl⟩ := hl
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id h.surj
  refine ⟨(f.comp l).comp (LinearMap.id - i.comp (s.comp k)) + s.comp k, fun x => ?_⟩
  change f (l (i x - i (s (k (i x))))) + s (k (i x)) = x
  rw [hk, ← map_sub, ← eq_sub_iff_add_eq]
  obtain ⟨y, hy⟩ := (h.exact (x - s (g x))).mp (by
    rw [map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun hs _).symm)
  rw [← hy]
  exact congrArg f (hl y)

end ShortSeq

lemma LeftSplit.bijective {n : ℕ} (hf : LeftSplit f)
    (hm : HasRank R M n) (hn : HasRank R N n) : Function.Bijective f := by
  refine ⟨hf.injective, ?_⟩
  obtain ⟨p, hp⟩ := hf
  exact fun y => ⟨_, hn.injective_of_surjective hm (f := p)
    (fun x => ⟨_, hp x⟩) (hp (p y))⟩

variable {S M' N' : Type} [CommRing S]
  [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
  {σ : R →+* S}

open scoped TensorProduct

/-- Constant-rank direct summands are compatible with base change
provided the evident square commutes. -/
lemma LeftSplit.isBC {n : ℕ} (hf : LeftSplit f)
    (hm : HasRank R M n) (hm' : HasRank S M' n)
    {j : M →ₛₗ[σ] M'} {k : N →ₛₗ[σ] N'} (hk : IsBC k) (f' : M' →ₗ[S] N')
    (comm : ∀ x, f' (j x) = k (f x)) :
    IsBC j := by
  obtain ⟨p, hp⟩ := hf
  let := σ.toAlgebra
  let i : M →ₛₗ[σ] S ⊗[R] M := extendSL ..
  have hi : IsBC i := isBC_extendSL ..
  apply hi.iff_bijective_lift.mpr
  apply LeftSplit.bijective _ (hm.tensor_left S) hm'
  let l := (hk.lift (i.comp p)).comp f'
  have e : l.comp (hi.lift j) = LinearMap.id := hi.ext fun x => by
    rw [LinearMap.comp_apply, IsBC.lift_apply]
    unfold l
    rw [LinearMap.comp_apply, comm, IsBC.lift_apply, LinearMap.comp_apply, hp]
    rfl
  exact ⟨l, DFunLike.congr_fun e⟩

end OAI.NumberTheory.Langlands
