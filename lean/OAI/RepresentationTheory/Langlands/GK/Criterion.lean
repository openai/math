module

public import OAI.NumberTheory.Langlands.SmRep.Defs
import OAI.NumberTheory.Langlands.SmRep.Avg
import OAI.RepresentationTheory.Langlands.GK.Coefficient
import OAI.RepresentationTheory.Langlands.GK.Vanishing
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A Gelfand-Kazhdan criterion

Use the criterion below with the diagonal subgroup (on GL×GL), or the
unipotent subgroup with a Whittaker character. We express it in terms of a
set `S` and function `χ` without bundling as a subgroup and character.

Suppose `A` and `B` are admissible irreducible smooth representations
dual to one another via the involution `θ`. Suppose we have nonzero
functionals `f`, `l` transforming by `χ` on `A`, `B`. Then `A`, `B`
are isomorphic in such a way that `f` and `l` are identified.

We prove this directly on smoothed coefficients. Consider
`D(U,g)=f(A(g) v(U,l))`, where `v(U,l)` is the smooth vector
in `A` representing `l` after averaging to level `U`. We show
symmetry upon swapping `A`, `B` by `GK.vanish`, using the symmetry
or bad-stabilizer hypothesis to get symmetry on suitable cosets.
-/

noncomputable section

open TopologicalSpace Filter

namespace OAI.RepresentationTheory.Langlands.GK

open NumberTheory.Langlands

variable {G : Type} [Group G] [TopologicalSpace G]

public structure Criterion (θ : G →ₜ* G) (S : Set G) (χ : G → ℂ) : Prop where
  invol : Function.Involutive θ
  nev (u) : u ∈ S → χ u ≠ 0
  stable (u) : u ∈ S → (θ u)⁻¹ ∈ S ∧ χ (θ u)⁻¹ = χ u
  dichotomy (x : G) :
    (∃ t ∈ S, θ (t * x) = (t * x)⁻¹) ∨
    ∃ u ∈ S, ∃ v ∈ S, u * x = x * v ∧ χ u ≠ χ v ∧
      ∃ H : Subgroup G, v ∈ H ∧ IsCompact (H : Set G)

public structure Pair (θ : G →ₜ* G) (A B : SmRep G) where
  invol : Function.Involutive θ
  ia : A.Irred
  ib : B.Irred
  aa : A.Admissible
  ab : B.Admissible
  p : A →ₗ[ℂ] B →ₗ[ℂ] ℂ
  nz : ∃ x y, p x y ≠ 0
  invariant (g x y) : p (A.ρ g x) (B.ρ (θ g) y) = p x y

@[expose] public def Eigen (S : Set G) (χ : G → ℂ) (A : SmRep G) (f : A →ₗ[ℂ] ℂ) : Prop :=
  ∀ g ∈ S, ∀ x, f (A.ρ g x) = χ g * f x

variable {θ : G →ₜ* G} {S : Set G} {χ : G → ℂ} {A B : SmRep G}

namespace Pair

open Topology.Langlands

variable (P : Pair θ A B)

@[expose] public def flip : Pair θ B A where
  invol := P.invol
  ia := P.ib
  ib := P.ia
  aa := P.ab
  ab := P.aa
  p := P.p.flip
  nz := by obtain ⟨x,y,h⟩ := P.nz; exact ⟨y,x,h⟩
  invariant g x y := by simpa only [P.invol g] using! P.invariant (θ g) y x

private theorem adj (g x y) :
    P.p (A.ρ g x) y = P.p x (B.ρ (θ g)⁻¹ y) := by
  simpa only [← B.ρ_mul, mul_inv_cancel, B.ρ_one] using P.invariant g x (B.ρ (θ g)⁻¹ y)

private theorem ext {x x'} (h : ∀ y, P.p x y = P.p x' y) : x = x' := by
  obtain ⟨z,y,hz⟩ := P.nz
  refine coeff_inj P.ia (P.p.flip y) ?_ fun g => ?_
  · intro eq
    exact hz (DFunLike.congr_fun eq z)
  · rw [LinearMap.flip_apply, LinearMap.flip_apply, P.adj, P.adj, h]

variable [IsTopologicalGroup G] {U : Subgroup G}

private theorem avg (hU : IsCO U) (x y) :
    P.p (A.avg U x) y = P.p x (B.avg (U.map θ.toMonoidHom) y) := by
  rw [← B.pull_avg θ hU.isCompact]
  exact A.pairing_avg (B.pull θ) hU.isCompact (fun x y => P.p x y) (by simp) (by simp)
    (fun g _ => P.invariant g) x y

private theorem smooth_exists (hU : IsCO U) (l : B →ₗ[ℂ] ℂ) :
    ∃ x ∈ A.fixed U, ∀ y, P.p x y = l (B.avg (U.map θ.toMonoidHom) y) := by
  have := P.aa _ hU.isOpen
  let F : A.fixed U →ₗ[ℂ] Module.Dual ℂ B := P.p.comp (A.fixed U).subtype
  have : l.comp (B.avg (U.map θ.toMonoidHom)) ∈ F.range := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := F.range),
      Submodule.mem_dualAnnihilator]
    intro y hy
    rw [Submodule.mem_dualCoannihilator] at hy
    suffices B.avg (U.map θ.toMonoidHom) y = 0 by
      rw [LinearMap.comp_apply, this, map_zero]
    refine P.flip.ext fun z => ?_
    change P.p z _ = P.p z 0
    rw [map_zero, ← P.avg hU]
    exact hy _ ⟨⟨_, A.avg_mem hU.isCompact z⟩, rfl⟩
  obtain ⟨⟨x,hx⟩,e⟩ := this
  exact ⟨x,hx, DFunLike.congr_fun e⟩

private def vec (U : Subgroup G) (l : B →ₗ[ℂ] ℂ) : A := by
  classical exact if h : IsCO U then (P.smooth_exists h l).choose else 0

private theorem vec_prop (hU : IsCO U) (l : B →ₗ[ℂ] ℂ) :
    P.vec U l ∈ A.fixed U ∧
      ∀ y, P.p (P.vec U l) y = l (B.avg (U.map θ.toMonoidHom) y) := by
  rw [vec, dite_eq_left hU]
  exact (P.smooth_exists hU l).choose_spec

private def D (f : A →ₗ[ℂ] ℂ) (l : B →ₗ[ℂ] ℂ) (U : Subgroup G) (g : G) : ℂ :=
  f (A.ρ g (P.vec U l))

private theorem refine_vec {V : Subgroup G} (hU : IsCO U) (hV : IsCO V) (h : V ≤ U)
    (l : B →ₗ[ℂ] ℂ) : A.avg U (P.vec V l) = P.vec U l := by
  refine P.ext fun y => ?_
  rw [P.avg hU, (P.vec_prop hV l).2, (P.vec_prop hU l).2, B.avg_avg_of_le_left]
  · exact hV.isCompact.image (map_continuous θ)
  · exact hU.isCompact.image (map_continuous θ)
  · exact Subgroup.map_mono h

variable {f : A →ₗ[ℂ] ℂ} {l : B →ₗ[ℂ] ℂ}

private theorem stabilizer (h : Criterion θ S χ)
    (hf : Eigen S χ A f) (hl : Eigen S χ B l)
    {u v x} (hu : u ∈ S) (hv : v ∈ S) (eq : u * x = x * v)
    (ne : χ u ≠ χ v) (hU : IsCO U) (hn : ∀ y, y ∈ U ↔ v * y * v⁻¹ ∈ U) :
    P.D f l U x = 0 := by
  have hc : IsCompact ((U.map θ.toMonoidHom : Subgroup G) : Set G) :=
    hU.isCompact.image (map_continuous θ)
  have mem (k) : k ∈ U.map θ.toMonoidHom ↔ θ k ∈ U := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      change θ (θ y) ∈ U; rwa [P.invol y]
    · exact fun hk => ⟨_, hk, P.invol k⟩
  obtain ⟨hv',he⟩ := h.stable v hv
  have act : A.ρ v (P.vec U l) = χ v • P.vec U l := by
    refine P.ext fun y => ?_
    rw [P.adj, (P.vec_prop hU l).2, map_smul, LinearMap.smul_apply, (P.vec_prop hU l).2,
      ← B.ρ_avg_conj hc hc, hl _ hv', he, smul_eq_mul]
    intro k
    rw [mem, mem, inv_inv, map_mul, map_mul, map_inv, P.invol v]
    conv_lhs => rw [hn, ← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]
  have mul : χ u * P.D f l U x = χ v * P.D f l U x := by
    unfold D
    rw [← hf _ hu, ← A.ρ_mul, eq, A.ρ_mul, act, map_smul, map_smul, smul_eq_mul]
  by_contra hn'
  exact ne (mul_right_cancel₀ hn' mul)

private theorem symmetric_v {x} (hU : IsCO U)
    (hn : ∀ y, y ∈ U ↔ x⁻¹ * θ y * x ∈ U) :
    A.ρ x (P.vec U l) ∈ A.fixed (U.map θ.toMonoidHom : Subgroup G) := by
  rintro _ ⟨y,hy,rfl⟩
  have := (P.vec_prop hU l).1 _ ((hn _).mp hy)
  simpa only [← A.ρ_mul, ← mul_assoc, mul_inv_cancel, one_mul]
    using! congrArg (A.ρ x) this

private theorem symmetric {x} (hx : θ x = x⁻¹) (hU : IsCO U)
    (hn : ∀ y, y ∈ U ↔ x⁻¹ * θ y * x ∈ U) :
    P.D f l U x = P.flip.D l f U x := by
  have hc : IsCompact ((U.map θ.toMonoidHom : Subgroup G) : Set G) :=
    hU.isCompact.image (map_continuous θ)
  calc
    _ = P.p (A.ρ x (P.vec U l)) (P.flip.vec U f) := by
      symm
      change P.flip.p _ _ = _
      rw [(P.flip.vec_prop hU f).2, A.avg_fixed hc (P.symmetric_v hU hn)]
      rfl
    _ = _ := by
      rw [P.adj, hx, inv_inv, (P.vec_prop hU l).2, B.avg_fixed hc (P.flip.symmetric_v hU hn)]
      rfl

private theorem refine_D {V : Subgroup G} (hU : IsCO U) (hV : IsCO V) (h : V ≤ U)
    (x : G) (he : ∀ k ∈ U, P.D f l V (x*k) = P.flip.D l f V (x*k)) :
    P.D f l U x = P.flip.D l f U x := by
  let J := V.comap U.subtype
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU.isCompact
  have : DiscreteTopology (U ⧸ J) :=
    QuotientGroup.discreteTopology (hV.isOpen.preimage continuous_subtype_val)
  have : Finite (U ⧸ J) := finite_of_compact_of_discrete
  let : Fintype (U ⧸ J) := Fintype.ofFinite _
  unfold D
  rw [← P.refine_vec hU hV h, ← P.flip.refine_vec hU hV h,
    A.avg_eq_sum_quotient hU.isCompact J Quotient.out Quotient.out_eq _
      (fun j hj => (P.vec_prop hV l).1 _ hj),
    B.avg_eq_sum_quotient hU.isCompact J Quotient.out Quotient.out_eq _
      (fun j hj => (P.flip.vec_prop hV f).1 _ hj)]
  simp only [map_smul, map_sum, ← A.ρ_mul, ← B.ρ_mul]
  exact congrArg (_ • ·) (Finset.sum_congr rfl fun q _ => he _ q.out.property)

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [SecondCountableTopology G]

private theorem symmetric_D (h : Criterion θ S χ)
    (hf : Eigen S χ A f) (hl : Eigen S χ B l)
    (hU : IsCO U) (g : G) :
    P.D f l U g = P.flip.D l f U g := by
  by_contra ne
  refine vanish θ.toMonoidHom (map_continuous θ)
    (fun V x => P.D f l V x ≠ P.flip.D l f V x) ?_ ?_ ?_ U hU g ne
  · intro V hV x hx k hk
    unfold D
    rw [A.ρ_mul, B.ρ_mul, (P.vec_prop hV l).1 _ hk, (P.flip.vec_prop hV f).1 _ hk]
    exact hx
  · intro K hK x hx V hV hv
    by_contra! hh
    exact hx (P.refine_D hK hV hv x hh)
  · intro x
    rcases h.dichotomy x with ⟨t,ht,e⟩ | ⟨u,hu,v,hv,e,n,H,vH,hH⟩
    · refine Or.inr ⟨(t*x)⁻¹, ?_, ?_⟩
      · intro y
        change (t*x)⁻¹ * θ (_ * θ y * _) * _ = y
        rw [inv_inv, map_mul, map_mul, map_inv, e, h.invol]
        rw [mul_assoc _ _ (t*x), inv_mul_cancel_right, inv_inv, inv_mul_cancel_left]
      · intro V hV hn hy
        apply hy
        apply mul_left_cancel₀ (h.nev t ht)
        unfold D
        rw [← hf _ ht, ← hl _ ht, ← A.ρ_mul, ← B.ρ_mul]
        simp only [inv_inv] at hn
        exact P.symmetric e hV hn
    · refine Or.inl ⟨v,H,hH,vH, fun V hV hn hy => hy ?_⟩
      rw [P.stabilizer h hf hl hu hv e n hV hn, P.flip.stabilizer h hl hf hu hv e n hV hn]

/-- Two twisted-dual irreducibles with χ-functionals are isomorphic by a
map respecting those functionals. -/
public theorem exists_iso (P : Pair θ A B) (h : Criterion θ S χ)
    (hf : Eigen S χ A f) (hf' : f ≠ 0) (hl : Eigen S χ B l) (hl' : l ≠ 0) :
    ∃ e : A.Iso B, ∀ x, l (e x) = f x := by
  obtain ⟨y, hy⟩ : ∃ y, l y ≠ 0 := by
    by_contra! e
    exact hl' (LinearMap.ext e)
  have ht : Tendsto θ (nhds 1) (nhds 1) := by
    simpa only [map_one] using (map_continuous θ).tendsto 1
  obtain ⟨U,hU,hs⟩ := exists_isCO_le (ht.eventually (B.smooth y))
  have hx : P.vec U l ≠ 0 := by
    intro he
    have hv : y ∈ B.fixed (U.map θ.toMonoidHom : Subgroup G) := by
      rintro _ ⟨u,hu,rfl⟩
      exact hs hu
    have eq := (P.vec_prop hU l).2 y
    rw [he, map_zero, LinearMap.zero_apply,
      B.avg_fixed (hU.isCompact.image (map_continuous θ)) hv] at eq
    exact hy eq.symm
  exact common_coeff P.ia P.ib f hf' l hl' _ hx _ (P.symmetric_D h hf hl hU)

end Pair
end OAI.RepresentationTheory.Langlands.GK
