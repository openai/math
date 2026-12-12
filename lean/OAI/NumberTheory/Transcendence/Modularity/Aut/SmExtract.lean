module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmFactor

/-!
# Isolating multiplicity spaces

For τ admissible irreducible, π semisimple over an algebraically closed
field, a linear form ℓ on τ, and x in π, define
`extract τ π ℓ x : τ.Hom' π` extracting the multiplicity coordinate of x
along ℓ. It is characterized by testing against intertwiners π→τ.
Upon evaluation at any y in τ this gives the action of a "matrix unit"
on any semisimple π. Its naturality makes it accessible via the density
theorem: on finite-dimensional pieces of finitely many π it can be
realized by a common element of the group algebra.

-/

@[expose] public section
noncomputable section

open Function
open scoped MonoidAlgebra

namespace Rep

universe u

variable {R G : Type*} [Field R] [Group G]
  {π : Rep.{u} R G} {σ : Rep R G} {τ : Rep R G}

/-- Multiplicity extraction (arbitrary outside the hypotheses). -/
def extract (τ : Rep R G) (π : Rep R G) (ℓ : τ →ₗ[R] R) :
    π →ₗ[R] τ.Hom' π :=
  Classical.epsilon fun e => ∀ (p : π.Hom' τ) x y, p (e x y) = ℓ (p x) • y

theorem IsIrred.hom_ext_proj (ht : τ.IsIrred) (hp : π.IsSS)
    {f g : τ.Hom' π} (h : ∀ (p : π.Hom' τ) y, p (f y) = p (g y)) :
    f = g := by
  by_contra! hn
  obtain ⟨p, he⟩ := hp.retract _ (ht.injective (sub_ne_zero.mpr hn))
  have := ht.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : τ)
  apply hx
  calc x = p (f x - g x) := (he x).symm
       _ = 0 := by rw [map_sub, h, sub_self]

namespace IsAI

variable [IsAlgClosed R] [TopologicalSpace G] [IsTopologicalGroup G]
  (ht : τ.IsAI) (hp : π.IsSS) (ℓ : τ →ₗ[R] R)
include ht

theorem proj_smul_map (f : τ.Hom' π) (p : π.Hom' τ) (x y : τ) :
    p ((ℓ x • f) y) = ℓ (p (f x)) • y := by
  obtain ⟨c, hc⟩ := ht.scalar (p.comp' f)
  change ∀ z, p (f z) = _ at hc
  change p (ℓ x • f y) = _
  rw [map_smul, hc, hc, map_smul, smul_smul, smul_eq_mul, mul_comm (ℓ x)]

include hp

theorem proj_extract (p : π.Hom' τ) (x : π) (y : τ) :
    p (extract τ π ℓ x y) = ℓ (p x) • y := by
  have h (v : π) : ∃ f : τ.Hom' π, ∀ (q : π.Hom' τ) z, q (f z) = ℓ (q v) • z := by
    induction v using hp.induction with
    | zero =>
      exact ⟨0, fun q z => by change q 0 = _; simp⟩
    | add u v hu hv =>
      obtain ⟨f, hf⟩ := hu
      obtain ⟨g, hg⟩ := hv
      exact ⟨f + g, fun q z => by
        change q (f z + g z) = _
        rw [map_add, hf, hg, map_add, map_add, add_smul]⟩
    | irred W hirr v hv =>
      by_cases he : W.rep.IsEquiv τ
      · obtain ⟨e⟩ := he.symm
        obtain ⟨a, ha⟩ := e.surjective ⟨v, hv⟩
        let g := W.subtype.comp' e.hom'
        have hg : g a = v := congrArg Subtype.val ha
        exact ⟨ℓ a • g, fun q z => by rw [ht.proj_smul_map, hg]⟩
      · refine ⟨0, fun q z => ?_⟩
        have : q v = 0 := DFunLike.congr_fun
          (hirr.eq_zero ht.irred he (q.comp' W.subtype)) ⟨v, hv⟩
        change q 0 = _
        rw [this, map_zero, map_zero, zero_smul]
  choose f hf using h
  let e : π →ₗ[R] τ.Hom' π :=
    { toFun := f
      map_add' := fun u v => ht.irred.hom_ext_proj hp fun q z => by
        change q (f (u + v) z) = q (f u z + f v z)
        rw [hf, map_add, map_add, map_add, hf, hf, add_smul]
      map_smul' := fun c v => ht.irred.hom_ext_proj hp fun q z => by
        change q (f (c • v) z) = q (c • f v z)
        rw [hf, map_smul, map_smul, map_smul, hf, smul_smul, smul_eq_mul] }
  exact Classical.epsilon_spec (p := fun e : π →ₗ[R] τ.Hom' π =>
    ∀ (q : π.Hom' τ) v z, q (e v z) = ℓ (q v) • z)
    ⟨e, fun q v => hf v q⟩ p x y

theorem extract_unique (x : π) (f : τ.Hom' π)
    (h : ∀ (p : π.Hom' τ) y, p (f y) = ℓ (p x) • y) :
    extract τ π ℓ x = f :=
  ht.irred.hom_ext_proj hp fun p y => (ht.proj_extract hp ℓ p x y).trans (h p y).symm

theorem extract_apply (f : τ.Hom' π) (x : τ) :
    extract τ π ℓ (f x) = ℓ x • f :=
  ht.extract_unique hp ℓ _ _ fun p => ht.proj_smul_map ℓ f p x

theorem extract_apply_apply (f : τ.Hom' π) (x y : τ) :
    extract τ π ℓ (f x) y = ℓ x • f y :=
  DFunLike.congr_fun (ht.extract_apply hp ℓ f x) y

theorem extract_map (hs : σ.IsSS) (f : π.Hom' σ) (x : π) :
    extract τ σ ℓ (f x) = f.comp' (extract τ π ℓ x) :=
  ht.extract_unique hs ℓ _ _ fun p => ht.proj_extract hp ℓ (p.comp' f) x

theorem map_extract (hs : σ.IsSS) (f : π.Hom' σ) (x : π) (y : τ) :
    f (extract τ π ℓ x y) = extract τ σ ℓ (f x) y :=
  DFunLike.congr_fun (ht.extract_map hp ℓ hs f x).symm y

theorem extract_pre (a : R[G]) (x : π) :
    extract τ π ℓ (π.ρ.asAlgebraHom a x) =
      extract τ π (ℓ ∘ₗ τ.ρ.asAlgebraHom a) x :=
  ht.extract_unique hp ℓ _ _ fun p y => by
    rw [ht.proj_extract hp, p.map_asAlgebraHom, LinearMap.comp_apply]

theorem extract_ρ (g : G) (x : π) :
    extract τ π ℓ (π.ρ g x) =
      extract τ π (ℓ ∘ₗ τ.ρ g) x :=
  ht.extract_unique hp ℓ _ _ fun p y => by
    rw [ht.proj_extract hp, p.map_ρ, LinearMap.comp_apply]

theorem extract_avg [CharZero R] (h : π.IsSmooth)
    {K : Subgroup G} (hK : IsCompact (K : Set G)) (x : π) :
    extract τ π ℓ (π.avg K x) =
      extract τ π (ℓ ∘ₗ τ.avg K) x :=
  ht.extract_unique hp ℓ _ _ fun p y => by
    rw [ht.proj_extract hp, p.map_avg h ht.smooth hK, LinearMap.comp_apply]

theorem extract_mem (W : π.Sub) {x : π} (hx : x ∈ W) (y : τ) :
    extract τ π ℓ x y ∈ W :=
  (ht.map_extract (hp.sub W) ℓ hp W.subtype ⟨x, hx⟩ y) ▸
    (extract τ W.rep ℓ ⟨x, hx⟩ y).property

theorem extract_density (y : τ) (N : Submodule R π) [Module.Finite R N] :
    ∃ a : R[G], ∀ x ∈ N, π.ρ.asAlgebraHom a x = extract τ π ℓ x y :=
  hp.density (τ.evalHom π y ∘ₗ extract τ π ℓ)
    (fun e x => (ht.map_extract hp ℓ hp e x y).symm) N

omit hp in
theorem extract_density_many {ι : Type*} [Finite ι] {P : ι → Rep R G}
    (hP : ∀ i, (P i).IsSS) (y : τ)
    (S : ∀ i, Submodule R (P i)) (hS : ∀ i, Module.Finite R (S i)) :
    ∃ a : R[G], ∀ i x, x ∈ S i → (P i).ρ.asAlgebraHom a x = extract τ (P i) ℓ x y := by
  classical
  let N : Submodule R (dsum P) := ⨆ i, (S i).map (dsumIn P i).toLinearMap
  have : Module.Finite R N := Module.Finite.iff_fg.mpr
    (Submodule.fg_iSup _ fun i => (Module.Finite.iff_fg.mp (hS i)).map _)
  obtain ⟨a, ha⟩ := ht.extract_density (.dsum hP) ℓ y N
  refine ⟨a, fun i x hx => dsumIn_injective P i ?_⟩
  rw [(dsumIn P i).map_asAlgebraHom, ht.map_extract (hP i) ℓ (.dsum hP)]
  exact ha _ (Submodule.mem_iSup_of_mem i ⟨x, hx, rfl⟩)

theorem extract_density_two {σ : Rep.{u} R G} (hs : σ.IsSS) (y : τ)
    (N : Submodule R π) [Module.Finite R N] (S : Submodule R σ) [Module.Finite R S] :
    ∃ a : R[G],
      (∀ x ∈ N, π.ρ.asAlgebraHom a x = extract τ π ℓ x y) ∧
      (∀ x ∈ S, σ.ρ.asAlgebraHom a x = extract τ σ ℓ x y) := by
  let P : Bool → Rep R G := fun i => cond i π σ
  let U : ∀ i, Submodule R (P i) := Bool.rec S N
  obtain ⟨a, ha⟩ := ht.extract_density_many ℓ (P := P) (Bool.rec hs hp) y U
    (Bool.rec (inferInstanceAs (Module.Finite R S)) (inferInstanceAs (Module.Finite R N)))
  exact ⟨a, ha true, ha false⟩

theorem extract_density_two_sum {σ : Rep.{u} R G} (hs : σ.IsSS) (y : τ)
    (N : Submodule R π) [Module.Finite R N] (S : Submodule R σ) [Module.Finite R S] :
    ∃ (n : ℕ) (a : Fin n → R) (g : Fin n → G),
      (∀ x ∈ N, extract τ π ℓ x y = ∑ i, a i • π.ρ (g i) x) ∧
      (∀ x ∈ S, extract τ σ ℓ x y = ∑ i, a i • σ.ρ (g i) x) := by
  obtain ⟨b, hp', hs'⟩ := ht.extract_density_two hp ℓ hs y N S
  obtain ⟨n, a, g, hb⟩ : ∃ (n : ℕ) (a : Fin n → R) (g : Fin n → G),
      (∑ i, MonoidAlgebra.single (g i) (a i)) = b := by
    let e := (Fintype.equivFin b.coeff.support).symm
    exact ⟨_, fun i => b.coeff (e i), fun i => e i,
      (e.sum_comp _).trans ((Finset.sum_attach _ (fun i => MonoidAlgebra.single i (b.coeff i))).trans
        b.sum_coeff_single)⟩
  rw [← hb] at hp' hs'
  refine ⟨n, a, g, fun x hx => (hp' x hx).symm.trans ?_,
    fun x hx => (hs' x hx).symm.trans ?_⟩ <;>
    simp [LinearMap.sum_apply, Representation.asAlgebraHom_single]

end IsAI

end Rep
