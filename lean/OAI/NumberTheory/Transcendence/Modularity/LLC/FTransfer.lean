module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmDefs
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing


open Representation

variable {Γ k : Type*} [Group Γ] [Field k]
variable {σ τ M V : Rep k Γ}

/-- From shared dual models (even without equivariance), no
detectable intertwiners if the model vanishes. -/
lemma zero_of_model_zero [Subsingleton M]
    (i : IntertwiningMap M.ρ σ.ρ.dual)
    (f : σ.Hom' V)
    (hf : ∀ ℓ : Module.Dual k V, ∃ m : M, ∀ x, ℓ (f x) = i m x) :
    f = 0 := by
  refine DFunLike.ext _ _ fun x => ?_
  change f x = 0
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro ℓ
  obtain ⟨m,hm⟩ := hf ℓ
  rw [hm, Subsingleton.elim m 0, map_zero]; rfl

private lemma has_precomp (i : IntertwiningMap M.ρ σ.ρ.dual) (hi : Function.Injective i)
    (j : IntertwiningMap M.ρ τ.ρ.dual) (P : Submodule k M) [FiniteDimensional k P] :
    ∃ s : τ →ₗ[k] σ, ∀ m ∈ P, ∀ x, i m (s x) = j m x := by
  let a : P →ₗ[k] σ →ₗ[k] k := i.toLinearMap ∘ₗ P.subtype
  let b : P →ₗ[k] τ →ₗ[k] k := j.toLinearMap ∘ₗ P.subtype
  obtain ⟨s,hs⟩ := Module.projective_lifting_property a.flip b.flip
    (LinearMap.flip_surjective_iff₁.mpr (hi.comp P.subtype_injective))
  exact ⟨s,fun m h x => DFunLike.congr_fun (DFunLike.congr_fun hs x) ⟨m,h⟩⟩

private lemma contragredient (i : IntertwiningMap M.ρ σ.ρ.dual)
    (m : M) (g : Γ) (x : σ) :
    i m (σ.ρ g x) = i (M.ρ g⁻¹ m) x := by
  rw [i.isIntertwining]
  change _ = i m (σ.ρ _ x)
  rw [inv_inv]

private lemma equiv_precomp (i : IntertwiningMap M.ρ σ.ρ.dual)
    (j : IntertwiningMap M.ρ τ.ρ.dual)
    (hi : Function.Injective i) (P : Submodule k M) (s : τ →ₗ[k] σ)
    (hs : ∀ m ∈ P, ∀ x, i m (s x) = j m x)
    (f : σ.Hom' V)
    (hf : ∀ ℓ : Module.Dual k V, ∃ m ∈ P, ∀ x, ℓ (f x) = i m x)
    (g : Γ) (y : τ) :
    f (s (τ.ρ g y)) = V.ρ g (f (s y)) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro ℓ
  obtain ⟨m,mP,a⟩ := hf ℓ
  obtain ⟨n,nP,b⟩ := hf (ℓ ∘ₗ V.ρ g)
  change ∀ x, ℓ (V.ρ g (f x)) = i n x at b
  have e : n = M.ρ g⁻¹ m :=
    hi (LinearMap.ext fun x => by
      rw [← b, ← f.isIntertwining, a, contragredient])
  rw [map_sub, a, b, hs _ mP, hs _ nP, contragredient, e, sub_self]

private lemma zero_precomp (i : IntertwiningMap M.ρ σ.ρ.dual)
    (j : IntertwiningMap M.ρ τ.ρ.dual)
    (hj : Function.Injective j) (P : Submodule k M) (s : τ →ₗ[k] σ)
    (hs : ∀ m ∈ P, ∀ x, i m (s x) = j m x)
    (f : σ.Hom' V)
    (hf : ∀ ℓ : Module.Dual k V, ∃ m ∈ P, ∀ x, ℓ (f x) = i m x)
    (h : ∀ y, f (s y) = 0) (x : σ) :
    f x = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro ℓ
  obtain ⟨m,mP,a⟩ := hf ℓ
  have : m = 0 := by
    apply hj
    rw [map_zero]
    ext y
    rw [← hs _ mP, ← a, h, map_zero]; rfl
  rw [a, this, map_zero]; rfl

/-- Transfer through a shared part of duals.

Suppose M embeds in the duals of both σ and τ. We want to
transfer linear maps σ → V across M, postcomposing with an
operator p on V which has the property that the matrix coefficients
factor through a finite part P of M. Choose s : τ → σ realizing
evaluations on P. Then postcomposing by p, precomposing by s
gives the claimed transfer.

The value formula implies in particular that the transfer is
natural with respect to operators on V commuting with Γ and p. -/
theorem exists_transfer (i : IntertwiningMap M.ρ σ.ρ.dual)
    (j : IntertwiningMap M.ρ τ.ρ.dual)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (P : Submodule k M) [FiniteDimensional k P]
    (p : V.Hom' V)
    (h : ∀ (f : σ.Hom' V) (ℓ : Module.Dual k V), ∃ m ∈ P,
      ∀ x, ℓ (p (f x)) = i m x) :
    ∃ T : σ.Hom' V →ₗ[k] τ.Hom' V,
      (∃ s : τ →ₗ[k] σ, ∀ f y, T f y = p (f (s y))) ∧
      ∀ f, T f = 0 ↔ ∀ x, p (f x) = 0 := by
  obtain ⟨s,hs⟩ := has_precomp i hi j P
  let T (f : σ.Hom' V) : τ.Hom' V :=
    { toLinearMap := p.toLinearMap ∘ₗ f.toLinearMap ∘ₗ s
      isIntertwining' := fun g =>
        LinearMap.ext (equiv_precomp i j hi P s hs (p.comp f) (h f) g) }
  let L : σ.Hom' V →ₗ[k] τ.Hom' V :=
    { toFun := T
      map_add' := fun f f' => DFunLike.ext _ _ fun y => map_add p (f (s y)) (f' (s y))
      map_smul' := fun c f => DFunLike.ext _ _ fun y => map_smul p c (f (s y)) }
  refine ⟨L, ⟨s, fun _ _ => rfl⟩, fun f => ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
  · exact zero_precomp i j hj P s hs (p.comp f) (h f) (DFunLike.congr_fun h0)
  · exact DFunLike.ext _ _ (fun y => h0 (s y))

/-- Sequence of projection operators restricting coefficients to a
smooth part; separation on all vectors. -/
structure Approx (U : ℕ → Subgroup Γ) (V : Rep k Γ) where
  p : ℕ → V.Hom' V
  fixed : ∀ n, ∀ g ∈ U n, ∀ v, V.ρ g (p n v) = p n v
  nested : ∀ {m n}, m ≤ n → ∀ v, p m (p n v) = p m v
  detect : ∀ v, (∀ n, p n v = 0) → v = 0

/-- Reads invariant functionals exactly. -/
def Reads (U : ℕ → Subgroup Γ) (i : IntertwiningMap M.ρ σ.ρ.dual) : Prop :=
  Function.Injective i ∧
  ∀ n, ∃ P : Submodule k M, FiniteDimensional k P ∧
    ∀ ℓ : Module.Dual k σ, (∀ g ∈ U n, ∀ x, ℓ (σ.ρ g x) = ℓ x) →
    ∃ m ∈ P, i m = ℓ

namespace Approx

variable {U : ℕ → Subgroup Γ} (A : Approx U V)

private lemma factors {i : IntertwiningMap M.ρ σ.ρ.dual} (hi : Reads U i) (n : ℕ) :
    ∃ P : Submodule k M, FiniteDimensional k P ∧
      ∀ (f : σ.Hom' V) (ℓ : Module.Dual k V), ∃ m ∈ P,
        ∀ x, ℓ (A.p n (f x)) = i m x := by
  obtain ⟨P,hP,h⟩ := hi.2 n
  refine ⟨P,hP,fun f ℓ => ?_⟩
  obtain ⟨m,hm,eq⟩ := h (ℓ ∘ₗ ((A.p n).comp f).toLinearMap)
    (fun g hg x => congrArg ℓ ((((A.p n).comp f).isIntertwining _ _ g x).trans
      (A.fixed _ _ hg (f x))))
  exact ⟨m,hm,DFunLike.congr_fun eq.symm⟩

include A in
lemma subsingleton {i : IntertwiningMap M.ρ σ.ρ.dual} (hi : Reads U i)
    [Subsingleton M] : Subsingleton (σ.Hom' V) := by
  have kill (f : σ.Hom' V) (n : ℕ) : (A.p n).comp f = 0 := by
    obtain ⟨P,-,h⟩ := A.factors hi n
    exact zero_of_model_zero i _ (fun ℓ => by
      obtain ⟨m,-,hm⟩ := h f ℓ; exact ⟨m,hm⟩)
  refine ⟨fun f g => sub_eq_zero.mp (DFunLike.ext _ _ (fun x => ?_))⟩
  exact A.detect _ (fun n => DFunLike.congr_fun (kill (f - g) n) x)

lemma finite_separate (L : Submodule k (σ.Hom' V)) [FiniteDimensional k L] :
    ∃ n, ∀ f ∈ L, (∀ x, A.p n (f x) = 0) → f = 0 := by
  let ker (n : ℕ) : Submodule k L :=
    { carrier := {f | ∀ x, A.p n (f.val x) = 0}
      zero_mem' := fun _ => map_zero (A.p n)
      add_mem' := fun {f g} hf hg x =>
        (map_add (A.p n) (f.val x) (g.val x)).trans (by rw [hf x, hg x, add_zero])
      smul_mem' := fun c f hf x => (map_smul (A.p n) c (f.val x)).trans (by rw [hf x, smul_zero]) }
  have anti : Antitone ker := by
    intro m n h f hf x
    rw [← A.nested h, hf x, map_zero]
  obtain ⟨_,⟨m,rfl⟩,hmin⟩ := Nat.lt_wfRel.wf.has_min
    (Set.range fun n => Module.finrank k (ker n)) (Set.range_nonempty _)
  refine ⟨m,fun f fm hf => DFunLike.ext _ _ (fun x => A.detect _ (fun n => ?_))⟩
  have le : ker m ≤ ker n := by
    rcases le_total n m with h | h
    · exact anti h
    exact (Submodule.eq_of_le_of_finrank_le (anti h)
      (le_of_not_gt (hmin _ ⟨n,rfl⟩))).ge
  exact le (show (⟨f,fm⟩ : L) ∈ ker m from hf) x

lemma transfer_injOn {i : IntertwiningMap M.ρ σ.ρ.dual}
    (hi : Reads U i) (j : IntertwiningMap M.ρ τ.ρ.dual)
    (hj : Function.Injective j)
    (L : Submodule k (σ.Hom' V)) [FiniteDimensional k L] :
    ∃ T : σ.Hom' V →ₗ[k] τ.Hom' V, Set.InjOn T L ∧
      ∃ n, ∃ s : τ →ₗ[k] σ, ∀ f y, T f y = A.p n (f (s y)) := by
  obtain ⟨n,hn⟩ := A.finite_separate L
  obtain ⟨P,hP,h⟩ := A.factors hi n
  obtain ⟨T,hs,hT⟩ := exists_transfer i j hi.1 hj P (A.p n) h
  exact ⟨T, fun f hf g hg e => sub_eq_zero.mp
    (hn _ (L.sub_mem hf hg) ((hT _).mp (by rw [map_sub, e, sub_self]))), n, hs⟩

end Approx


end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing
