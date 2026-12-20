module

public import OAI.NumberTheory.ShaAV.SF.Jets.Arena
public import OAI.NumberTheory.ShaAV.Torus.API
public import OAI.NumberTheory.ShaAV.MX.Eval.Pole

import OAI.NumberTheory.RankCircuits.Place.API
import OAI.NumberTheory.RankCircuits.EC.Extend

/-!
# Setup for transfer matrices

All geometric data are fixed, and in particular not allowed to depend
on the torsor. Meanings of "fixed" include: the variety, field of
definition, torus comparisons, chart parameters, polarization and
duplication law, Hilbert constants, etc.

The **dynamic** data include a wide variety of arithmetic information
that can vary as the scale parameter `u` changes, such as the set of
places for which we need integrality, or the pole hyperplane. Many of
the height bounds in what follows are for expressions depending on
these data, only *asymptotically* controlled in terms of the fixed
and scale parameters.

This file and `Arena` adapt ideas and code of `ShaFiniteness.Jets.Arena`.
-/

@[expose] public section
noncomputable section

namespace SAV.MX

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter

/-- Places needed for local integrality etc.: the horizontal prime,
and the nonexceptional primes of ramification in the moving field. -/
def needed (K : Amb) [NumberField K] (p : Nat.Primes)
    (exc : Finset Nat.Primes) : Set Nat.Primes :=
  {q | q = p ∨ (q ∉ exc ∧ ¬Unram K q)}

structure DynData (X : AV) where
  u : ParamV
  dim : u.dim = X.g
  K : Amb
  [num : NumberField K]
  [gal : IsGalois ℚ K]
  defined : X.Defined K

  p : Nat.Primes
  p_large : u.P ≤ Real.log p.val
  p_small : Real.log p.val ≤ 2 * u.P
  unram : Unram K p
  imag : ∃ i : K, i ^ 2 = -1
  theta : K
  theta_unit : ∀ q (v : FinEmb K q), ‖v theta‖ = 1
  theta_arch : ∀ v : Arch K, ‖v theta‖ ≤ Real.exp 1
  exc : Finset Nat.Primes
  exc_cost : (∑ q ∈ exc, diffLog K q) ≤ u.L ^ 2
  active : Finset Gal(K/ℚ)
  active_many : (Nat.card Gal(K/ℚ) : ℝ) ≤ u.Y * (active.card : ℝ)
  active_inertia : ∀ q ∉ exc, ∀ (w : FinEmb K q) (σ τ : Gal(K/ℚ)),
    IsInertia w (σ * τ⁻¹) → (σ ∈ active ↔ τ ∈ active)
  action : Gal(K/ℚ) → (u.Γ ≃+ u.Γ)
  action_inertia : ∀ q ∉ exc, ∀ (w : FinEmb K q) (σ τ : Gal(K/ℚ)),
    IsInertia w (σ * τ⁻¹) → action σ = action τ

  tor : u.Γ ≃+ X.torsion u.D
  Z : Set X
  finite : Z.Finite
  rat : ∀ z ∈ Z, X.Rat K z
  full : ∀ z : X, u.D • z = 0 → z ∈ Z
  b : X.ι → ℂ
  pole : Pole X K b
  avoid : ∀ q ∈ needed K p exc, ∀ (e : ℂ ≃+* Cp q),
    ∀ d : ℕ, d ∣ u.D → ∀ z ∈ Z,
      X.size (.fin e) (d • z) ≤ (World.fin e).v (b ⬝ᵥ X.coord (d • z))
  largeResidue : ∀ q ∈ needed K p exc, ∀ (e : ℂ ≃+* Cp q),
    ∃ S : Finset ℂ, Z.ncard < S.card ∧
      (∀ x ∈ S, x ∈ K ∧ ‖e x‖ ≤ 1) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ‖e (x - y)‖ = 1

namespace DynData
attribute [instance] num gal

variable {X : AV} (A : DynData X)

abbrev need : Set Nat.Primes := needed A.K A.p A.exc
def Hot (q : Nat.Primes) : Prop := q ∉ A.exc ∧ ¬Unram A.K q

def h (σ : Gal(A.K/ℚ)) : A.K := σ⁻¹ A.theta

lemma need_finite : A.need.Finite :=
  have hr : Set.Finite {q | ¬Unram A.K q} := cofinite_unram A.K
  (hr.insert A.p).subset fun _ h => Or.imp_right And.right h

lemma p_mem : A.p ∈ A.need := .inl rfl

lemma zero_mem : (0 : X) ∈ A.Z := A.full 0 (smul_zero _)

lemma tor_killed (t : A.u.Γ) : A.u.D • (A.tor t : X) = 0 :=
  (A.tor t).property

lemma tor_mem (t : A.u.Γ) : (A.tor t : X) ∈ A.Z :=
  A.full _ (A.tor_killed t)

lemma avoid_ne {d : ℕ} (hd : d ∣ A.u.D) {z : X} (hz : z ∈ A.Z) :
    A.b ⬝ᵥ X.coord (d • z) ≠ 0 := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (ℂ ≃+* Cp A.p))
  intro h
  have := A.avoid A.p A.p_mem e d hd z hz
  rw [h, map_zero] at this
  exact this.not_gt (X.size_pos ..)

end DynData

/-- Eventually for the dynamic parameters: `u` sufficiently large
and needed primes sufficiently good. No independence is required. -/
def large (X : AV) : Filter (DynData X) where
  sets := {s | ∃ S : Finset Nat.Primes, ∀ᶠ u in largeV X.g,
    ∀ A : DynData X, A.u = u → (∀ q ∈ A.need, q ∉ S) → A ∈ s}
  univ_sets := ⟨∅, Eventually.of_forall fun _ _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨S,hs⟩ hst
    exact ⟨S, hs.mono fun _ h A hu hg => hst (h A hu hg)⟩
  inter_sets := by
    rintro s t ⟨S,hs⟩ ⟨T,ht⟩
    refine ⟨S ∪ T, (hs.and ht).mono ?_⟩
    rintro _ ⟨h, h'⟩ A hu hg
    exact ⟨h A hu (fun q hq hS => hg q hq (Finset.mem_union_left T hS)),
      h' A hu (fun q hq hT => hg q hq (Finset.mem_union_right S hT))⟩

variable (X : AV)

lemma eventually_large {p : DynData X → Prop} :
    (∀ᶠ A in large X, p A) ↔
      ∃ S : Finset Nat.Primes, ∀ᶠ u in largeV X.g,
        ∀ A : DynData X, A.u = u → (∀ q ∈ A.need, q ∉ S) → p A :=
  Iff.rfl

lemma eventually_need {p : Nat.Primes → Prop} (hp : ∀ᶠ q in cofinite, p q) :
    ∀ᶠ A in large X, ∀ q ∈ A.need, p q := by
  have h : Set.Finite {q | ¬p q} := hp
  refine (eventually_large X).mpr ⟨h.toFinset, Eventually.of_forall ?_⟩
  intro _ A _ hg q hq
  by_contra h'
  exact hg q hq (h.mem_toFinset.mpr h')

lemma tendsto_u : Tendsto DynData.u (large X) (largeV X.g) :=
  tendsto_def.mpr fun s hs => (eventually_large X).mpr
    ⟨∅, (show ∀ᶠ u in largeV X.g, u ∈ s from hs).mono fun _ h _ hu _ => hu.symm ▸ h⟩

lemma tendsto_Y : Tendsto (fun A => A.u.Y) (large X) atTop :=
  ParamV.tendsto_Y.comp (tendsto_u X)

lemma tendsto_L : Tendsto (fun A => A.u.L) (large X) atTop :=
  ParamV.tendsto_L.comp (tendsto_u X)

lemma eventually_ge_Y (r : ℝ) : ∀ᶠ A in large X, r ≤ A.u.Y :=
  (tendsto_natCast_atTop_atTop.comp (tendsto_Y X)).eventually (eventually_ge_atTop r)

lemma eventually_ge_L (r : ℝ) : ∀ᶠ A in large X, r ≤ A.u.L :=
  (tendsto_L X).eventually (eventually_ge_atTop r)

end SAV.MX
