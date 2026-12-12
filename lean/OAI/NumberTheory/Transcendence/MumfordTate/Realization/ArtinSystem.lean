module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.BaseDefs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import OAI.NumberTheory.Transcendence.Groups.Affine.Twist
import OAI.NumberTheory.Transcendence.MumfordTate.G.ConjugateField

/-!
# Matrix description of Artin systems

Explicitly in the Betti basis indexed by embeddings and arbitrary
de Rham basis with corresponding elements d of k.
-/

public noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.Groups.RSys
open MumfordTate

variable {k : Type} [Field k] [NumberField k] [DecidableEq (k →+* ℂ)]

structure ArtinSystem (X : Sys ⊥ (k →+* ℂ)) (d : (k →+* ℂ) → k) : Prop where
  period (s j) : X.P⁻¹ s j = s (d j)
  hodge (x) : X.T (.hod x) = 1
  rho (p) (σ : GalC) (s j) : X.rho p (resBot σ) (σ.toRingHom.comp s) j = if s = j then 1 else 0
  pad (p ι) : X.T (.pad p ι) = 1

namespace ArtinSystem

variable {X : Sys ⊥ (k →+* ℂ)} {d : (k →+* ℂ) → k} (h : X.ArtinSystem d)
include h

lemma rho_apply (p : Nat.Primes) (σ : GalC) (s j) :
    X.rho p (resBot σ) s j = if σ.symm.toRingHom.comp s = j then 1 else 0 := by
  convert h.rho p σ (σ.symm.toRingHom.comp s) j using 2
  ext x; simp

lemma entry_zero_or_one (p : Nat.Primes) (g : GK ⊥) (s j) :
    X.rho p g s j = 0 ∨ X.rho p g s j = 1 := by
  obtain ⟨σ,rfl⟩ := resBot_surjective g
  rw [h.rho_apply]
  split <;> simp

lemma rat (p : Nat.Primes) (g : GK ⊥) :
    IsRationalPoint ℚ (X.rho p g) := by
  rw [isRationalPoint_gl_iff, isRationalPoint_matrix_iff]
  intro s j τ _
  rcases h.entry_zero_or_one p g s j with e|e <;> simp [e]

lemma finite (p : Nat.Primes) :
    (Set.range (X.rho p)).Finite := by
  let M := k →+* ℂ
  let f (g : GL M ℂ) (s j : M) := g s j
  have : {a : M → M → ℂ | ∀ s, a s ∈ {b | ∀ j, b j ∈ ({0,1} : Set ℂ)}}.Finite :=
    Set.Finite.pi' (fun _ => Set.Finite.pi' (fun _ => by simp))
  have hf : Function.Injective f := fun _ _ e => Units.ext e
  apply Set.Finite.of_finite_image _ hf.injOn
  apply this.subset
  rintro _ ⟨_,⟨g,rfl⟩,rfl⟩ s j
  exact h.entry_zero_or_one p g s j

lemma jump (p : Nat.Primes) (σ : GalC) :
    X.jump σ = X.rho p (resBot σ) := by
  rw [RSys.jump, ← eq_mul_inv_iff_mul_eq, ← twist_inv]
  ext s j
  rw [Units.val_mul, Matrix.mul_apply]
  simp only [show ∀ i, (X.rho p (resBot σ)).val s i =
            if σ.symm.toRingHom.comp s = i then 1 else 0 from h.rho_apply p σ s,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change _ = σ (X.P⁻¹ _ _)
  rw [h.period, h.period]
  simp

lemma pp (p : Nat.Primes) (ι) : X.pp p ι = X.P := by simp [RSys.pp, h.pad]

lemma rho_resBot_eq_one_iff (p : Nat.Primes) (σ : GalC) :
    X.rho p (resBot σ) = 1 ↔ ∀ s : k →+* ℂ, σ.toRingHom.comp s = s := by
  constructor
  · intro e s
    have h₁ := h.rho p σ s s
    rw [e] at h₁
    simpa [Matrix.one_apply] using h₁
  · intro he
    ext s j
    have h₁ := h.rho p σ s j
    rw [he] at h₁
    simpa [Matrix.one_apply] using h₁

lemma artinFor {L : IntermediateField ℚ ℂ} {s : k →+* ℂ}
    (hs : (L : Set ℂ) ⊆ Set.range s) : X.ArtinFor L where
  rat := h.rat
  finite := h.finite
  jump := h.jump
  pp := h.pp
  mem_GK p g e := by
    obtain ⟨σ,rfl⟩ := resBot_surjective g
    have m := (h.rho_resBot_eq_one_iff _ _).mp e s
    refine (mem_GK L).mpr fun x hx => ?_
    obtain ⟨a, ha⟩ := hs hx
    rw [resBot_val, Subtype.ext_iff, galCRes_coe, ← ha]
    exact DFunLike.congr_fun m a

end ArtinSystem

lemma bijective_artin_eval {V : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Module.Basis (k →+* ℂ) ℚ V) (ev : V →ₗ[ℚ] k)
    (Q : GL (k →+* ℂ) ℂ)
    (hQ : ∀ s j, Q s j = s (ev (b j))) :
    Function.Bijective ev := by
  have : Module.Finite ℚ V := Module.Finite.of_basis b
  have hdim := (Module.finrank_eq_card_basis b).trans (NumberField.Embeddings.card k ℂ)
  suffices Function.Injective ev from
    ⟨this, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp this⟩
  refine (injective_iff_map_eq_zero ev).mpr fun x hx => ?_
  have : (fun j => ((b.repr x j : ℚ) : ℂ)) = 0 := by
    apply mulVec_injective_of_isUnit Q.isUnit
    rw [mulVec_zero]
    funext s
    have hv : ev (∑ j, b.repr x j • b j) = 0 := (b.sum_repr x).symm ▸ hx
    rw [map_sum] at hv
    simpa [Matrix.mulVec, dotProduct, hQ, Rat.smul_def, mul_comm] using congrArg s hv
  apply b.repr.injective
  rw [map_zero]
  ext j
  simpa using congrFun this j

end OAI.NumberTheory.Transcendence.Groups.RSys
