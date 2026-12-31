module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Modes.Multiplicity

/-! Multiplicity by the number of linearly independent copies. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Modes

open Representation Function Module
open Representation.IntertwiningMap

local infixr:50 " ⟶ " => IntertwiningMap

section count
variable {G D W R : Type*} [Field R] [Group G]
  [AddCommGroup D] [Module R D] [AddCommGroup W] [Module R W]
  (τ : Representation R G D) (σ : Representation R G W)

@[expose] def Contains (n : ℕ) : Prop :=
  ∃ f : Fin n → τ ⟶ σ,
    ∀ v : Fin n → D, ∑ i, f i (v i) = 0 → v = 0

variable {τ σ} {n : ℕ} (f : Fin n → τ ⟶ σ)

private def post : (Fin n → τ ⟶ τ) →ₗ[R] (τ ⟶ σ) where
  toFun a := ∑ i, (f i).comp (a i)
  map_add' _ _ := by ext; simp [IntertwiningMap.sum_apply, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [IntertwiningMap.sum_apply, Finset.smul_sum]

private def vec : (Fin n → D) →ₗ[R] W where
  toFun v := ∑ i, f i (v i)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

private lemma post_apply (a : Fin n → τ ⟶ τ) (x : D) :
    post f a x = vec f (fun i => a i x) := by
  change (∑ i, (f i).comp (a i)) x = _
  rw [IntertwiningMap.sum_apply]
  rfl

private lemma vec_equiv (g : G) (v : Fin n → D) :
    σ g (vec f v) = vec f (fun i => τ g (v i)) := by
  simp [vec, isIntertwining]

private lemma post_injective (h : Injective (vec f)) : Injective (post f) := by
  intro a b hab
  funext i
  ext x
  have p : post f a x = post f b x := by rw [hab]
  rw [post_apply, post_apply] at p
  exact congrFun (h p) i

variable [τ.IsIrreducible]

private lemma step (h : Injective (vec f)) (h' : ¬ Surjective (post f)) :
    Contains τ σ (n+1) := by
  unfold Surjective at h'
  obtain ⟨a, ha⟩ := not_forall.mp h'
  let S : Subrepresentation τ := {
    toSubmodule := (LinearMap.range (vec f)).comap a.toLinearMap
    apply_mem_toSubmodule := by
      intro g x hx
      obtain ⟨v, hv : _ = a x⟩ := hx
      refine ⟨fun i => τ g (v i), ?_⟩
      change _ = a _
      rw [← vec_equiv, hv, isIntertwining]
  }
  rcases eq_bot_or_eq_top S with hs | hs
  · refine ⟨Fin.cons a f, fun v hv => ?_⟩
    rw [Fin.sum_univ_succ] at hv
    simp only [Fin.cons_zero, Fin.cons_succ] at hv
    change a (v 0) + vec f (fun i => v i.succ) = 0 at hv
    have : v 0 ∈ S := by
      rw [add_eq_zero_iff_eq_neg] at hv
      refine ⟨-(fun i => v i.succ), ?_⟩
      exact (map_neg _ _).trans hv.symm
    rw [hs] at this
    change v 0 = 0 at this
    rw [this, map_zero, zero_add, ← map_zero (vec f)] at hv
    funext i
    exact Fin.cases this (congrFun (h hv)) i
  · apply False.elim
    apply ha
    have hall (x : D) : ∃ v, vec f v = a x := by
      change x ∈ S
      rw [hs]
      trivial
    choose v hv using hall
    let l : D →ₗ[R] Fin n → D := {
      toFun := v
      map_add' := fun _ _ => h (by simp [hv])
      map_smul' := fun _ _ => h (by simp [hv])
    }
    refine ⟨fun i => ⟨(LinearMap.proj i).comp l, fun g => LinearMap.ext fun x => ?_⟩, ?_⟩
    · have : v (τ g x) = fun i => τ g (v x i) :=
        h (by rw [← vec_equiv, hv, hv, isIntertwining])
      exact congrFun this i
    · refine DFunLike.ext _ _ fun x => ?_
      rw [post_apply]
      exact hv x

variable [FiniteDimensional R (τ ⟶ σ)]

theorem contains_iff (d : 0 < finrank R (τ ⟶ τ)) :
    Contains τ σ n ↔ n * finrank R (τ ⟶ τ) ≤ finrank R (τ ⟶ σ) := by
  have := finite_of_finrank_pos d
  constructor
  · rintro ⟨f, h⟩
    simpa [finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective
      (post_injective f ((injective_iff_map_eq_zero _).mpr h))
  · induction n with
    | zero => exact fun _ => ⟨0, fun _ _ => Subsingleton.elim _ _⟩
    | succ n ih =>
      rw [Nat.succ_mul]
      intro h
      obtain ⟨f, hf⟩ := ih (by omega)
      refine step f ((injective_iff_map_eq_zero _).mpr hf) fun hs => ?_
      have := LinearMap.finrank_le_finrank_of_surjective hs
      simp [finrank_pi_fintype] at this
      omega

theorem RealTable.copies {m : ℕ}
    (h : RealTable m (finrank R (τ ⟶ τ)) (finrank R (τ ⟶ σ))) :
    Contains τ σ n ↔ n ≤ if finrank R (τ ⟶ τ) = 4 then m else 2*m := by
  unfold RealTable at h
  rw [contains_iff (by omega)]
  rcases h with ⟨d, _⟩ | ⟨d|d, _⟩ <;> rw [d] <;> split <;> omega

end count

/-! Package the real table and basis conclusions. The header of the table
uses real dimension (so in particular applies with ℝ, ℂ and ℍ).
The number of copies is certified as the maximum n such that n copies
of τ inject as a direct sum. -/

variable {G V W : Type*} [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (ρ : Representation ℂ G V) (σ : Representation ℂ G W)

attribute [local instance] InnerProductSpace.complexToReal

structure RealCounts {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    (τ : Representation ℝ G D) (m : ℕ) : Prop where
  finite : FiniteDimensional ℝ (τ ⟶ realRep σ)
  table : RealTable m (finrank ℝ (τ ⟶ τ)) (finrank ℝ (τ ⟶ realRep σ))
  copies (n : ℕ) :
    Contains τ (realRep σ) n ↔ n ≤ if finrank ℝ (τ ⟶ τ) = 4 then m else 2*m
  basis : ∃ b : Basis (Fin (finrank ℝ (τ ⟶ realRep σ))) ℝ (τ ⟶ realRep σ),
    ∀ x : D, ‖x‖ = 1 → Orthonormal ℝ (fun i => b i x)

@[expose] def RealResult : Prop :=
  ρ.IsIrreducible →
    ∀ {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [Nontrivial D]
      [FiniteDimensional ℝ D] (τ : Representation ℝ G D), τ.IsIrreducible →
      (∀ g x, ‖τ g x‖ = ‖x‖) →
      (∃ f : τ ⟶ realRep ρ, Injective f) →
      RealCounts σ τ (finrank ℂ (ρ ⟶ σ))

theorem realResult [FiniteDimensional ℂ V] [FiniteDimensional ℂ (ρ ⟶ σ)]
    (hu : ∀ g x, ‖σ g x‖ = ‖x‖) (ha : HasAnti σ) :
    RealResult ρ σ := by
  rintro _ D _ _ _ _ τ _ hd ⟨f, hf⟩
  obtain ⟨h, t⟩ := real_table ha f hf
  exact ⟨h, t, fun _ => t.copies, real_basis hd hu⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Modes
