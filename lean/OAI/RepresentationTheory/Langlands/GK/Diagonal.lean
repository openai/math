module

public import OAI.RepresentationTheory.Langlands.GK.Criterion
public import OAI.NumberTheory.Langlands.SmRep.Constructions
import OAI.NumberTheory.Langlands.SmRep.Irred
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Applying GK on G × G

If A, B are twisted-dual irreducibles, we can apply the criterion for the diagonal
subgroup to A ⊠ B^θ and B ⊠ A^θ. The resulting isomorphism gives A ≅ B.
-/

noncomputable section

open TensorProduct TopologicalSpace

namespace OAI.RepresentationTheory.Langlands.GK

open NumberTheory.Langlands

variable {G : Type} [Group G] [TopologicalSpace G]
  {θ : G →ₜ* G} {A B : SmRep G}

/-- Local input from basic smooth rep theory. -/
public structure Aux (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Prop where
  pull (A : SmRep G) (θ : G →ₜ* G) : Function.Involutive θ → A.Irred → A.Admissible →
    (A.pull θ).Irred ∧ (A.pull θ).Admissible
  outer (A B : SmRep G) : A.Irred → B.Irred → A.Admissible → B.Admissible →
    (A.outer B).Irred ∧ (A.outer B).Admissible
  dual (A : SmRep G) : A.Irred → A.Admissible → A.dual.Irred ∧ A.dual.Admissible
  schur (A : SmRep G) : A.Irred → A.Admissible →
    ∀ L : A.Iso A, ∃ c : ℂ, ∀ x, L x = c • x

-- slicing an outer tensor product isomorphism
private theorem slice {C D : SmRep G} [Nontrivial D]
    (ha : A.Irred) (hb : B.Irred) (e : (A.outer C).Iso (B.outer D)) : A.IsIso B := by
  obtain ⟨d,hd⟩ := exists_ne (0 : D)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℂ hd
  let T : B.outer D →ₗ[ℂ] B := (TensorProduct.rid ℂ B).toLinearMap.comp (TensorProduct.map LinearMap.id f)
  have ht (b w) : T (b ⊗ₜ[ℂ] w) = f w • b := by
    change TensorProduct.rid ℂ B ((TensorProduct.map LinearMap.id f) (b ⊗ₜ[ℂ] w)) = _
    rw [map_tmul, rid_tmul, LinearMap.id_apply]
  have hc (g) (v : B ⊗[ℂ] D) : T ((B.outer D).ρ (g,1) v) = B.ρ g (T v) := by
    induction v with
    | add _ _ hv hw => rw [map_add, map_add, map_add, map_add, hv, hw]
    | tmul b w => rw [SmRep.outer_ρ_tmul, D.ρ_one, ht, ht, map_smul]
  let L (c : C) : A.Hom B := {
    toLinearMap := (T.comp e.toLinearMap).comp ((mk ℂ A C).flip c)
    comm' := fun g a => by
      change T (e (A.ρ g a ⊗ₜ[ℂ] c)) = B.ρ g (T (e (a ⊗ₜ[ℂ] c)))
      rw [← hc, ← e.comm, SmRep.outer_ρ_tmul, C.ρ_one] }
  by_contra hn
  have hall (v : A ⊗[ℂ] C) : T (e v) = 0 := by
    induction v with
    | add _ _ hv hw => rw [map_add, map_add, hv, hw, add_zero]
    | tmul a c =>
      have : L c = 0 := by_contra fun h => hn (ha.isIso hb h)
      exact DFunLike.congr_fun this a
  have := hb.nontrivial
  obtain ⟨b,hb⟩ := exists_ne (0 : B)
  obtain ⟨v,hv⟩ := e.surjective (b ⊗ₜ[ℂ] d)
  specialize hall v
  rw [hv, ht, hf, one_smul] at hall
  exact hb hall

variable [IsTopologicalGroup G]

private theorem Pair.outer_nonempty {C D : SmRep G} (P : Pair θ A B) (Q : Pair θ C D)
    (aux : Aux G) : Nonempty (Pair (θ.prodMap θ) (A.outer C) (B.outer D)) := by
  let p : A.outer C →ₗ[ℂ] B.outer D →ₗ[ℂ] ℂ :=
    (dualDistrib ℂ B D).comp (TensorProduct.map P.p Q.p)
  have hp (a c b d) : p (a ⊗ₜ[ℂ] c) (b ⊗ₜ[ℂ] d) = P.p a b * Q.p c d := by
    change (dualDistrib ℂ B D (TensorProduct.map P.p Q.p (a ⊗ₜ[ℂ] c))) (b ⊗ₜ[ℂ] d) = _
    rw [map_tmul]
    exact dualDistrib_apply ..
  obtain ⟨ia,aa⟩ := aux.outer A C P.ia Q.ia P.aa Q.aa
  obtain ⟨ib,ab⟩ := aux.outer B D P.ib Q.ib P.ab Q.ab
  refine ⟨⟨fun g => Prod.ext (P.invol g.1) (P.invol g.2),ia,ib,aa,ab,p,?_,?_⟩⟩
  · obtain ⟨a,b,h⟩ := P.nz
    obtain ⟨c,d,k⟩ := Q.nz
    exact ⟨a ⊗ₜ[ℂ] c,b ⊗ₜ[ℂ] d, by rw [hp]; exact mul_ne_zero h k⟩
  intro g x y
  change p ((A.outer C).ρ g x) ((B.outer D).ρ (θ g.1, θ g.2) y) = _
  change A ⊗[ℂ] C at x
  induction x with
  | add _ _ hx hy =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, hx, hy]
    rfl
  | tmul a c =>
    change B ⊗[ℂ] D at y
    induction y with
    | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul b d =>
      rw [SmRep.outer_ρ_tmul, SmRep.outer_ρ_tmul, hp, hp, P.invariant, Q.invariant]

private def Pair.pull (P : Pair θ A B) (aux : Aux G) :
    Pair θ (A.pull θ) (B.pull θ) where
  invol := P.invol
  ia := (aux.pull _ _ P.invol P.ia P.aa).1
  ib := (aux.pull _ _ P.invol P.ib P.ab).1
  aa := (aux.pull _ _ P.invol P.ia P.aa).2
  ab := (aux.pull _ _ P.invol P.ib P.ab).2
  p := P.p
  nz := P.nz
  invariant g := P.invariant (θ g)

omit [IsTopologicalGroup G] in
private theorem Pair.eval_exists (P : Pair θ A B) :
    ∃ f, Eigen {x | x.1 = x.2} 1 (A.outer (B.pull θ)) f ∧ f ≠ 0 := by
  let f : A.outer (B.pull θ) →ₗ[ℂ] ℂ := lift P.p
  have hf (a : A) (b : B.pull θ) : f (a ⊗ₜ[ℂ] b) = P.p a b := lift.tmul ..
  refine ⟨f, ?_, ?_⟩
  · rintro ⟨g,k⟩ (h : g = k) x
    subst k
    rw [Pi.one_apply, one_mul]
    change A ⊗[ℂ] (B.pull θ) at x
    induction x with
    | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul a b =>
      rw [SmRep.outer_ρ_tmul, hf, hf]
      exact P.invariant g a b
  · obtain ⟨a,b,h⟩ := P.nz
    intro he
    exact h (by rw [← hf, he]; rfl)

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [SecondCountableTopology G]

public theorem Pair.diagonal (P : Pair θ A B) (aux : Aux G)
    (symm : ∀ x y : G, ∃ t, θ (t*x) = (t*x)⁻¹ ∧ θ (t*y) = (t*y)⁻¹) :
    A.IsIso B := by
  have c : Criterion (θ.prodMap θ) {x | x.1 = x.2} 1 := {
    invol := fun g => Prod.ext (P.invol g.1) (P.invol g.2)
    nev := fun _ _ => one_ne_zero
    stable := fun _ h => ⟨congrArg (fun u => (θ u)⁻¹) h,rfl⟩
    dichotomy := fun x => by
      obtain ⟨t,h,k⟩ := symm x.1 x.2
      exact .inl ⟨(t,t),rfl,Prod.ext h k⟩ }
  obtain ⟨pq⟩ := P.outer_nonempty (P.flip.pull aux) aux
  obtain ⟨f,hf,hf'⟩ := P.eval_exists
  obtain ⟨l,hl,hl'⟩ := P.flip.eval_exists
  obtain ⟨e,_⟩ := pq.exists_iso c hf hf' hl hl'
  have : Nontrivial (A.pull θ) := P.ia.nontrivial
  exact slice P.ia P.ib e


omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [SecondCountableTopology G] in
private theorem eval_nz (ia : A.dual.Irred) : ∃ x y, A.eval x y ≠ 0 := by
  have := ia.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : A.dual)
  use x
  by_contra! e
  exact hx (A.eval_injective (by rw [map_zero]; exact LinearMap.ext e))

public theorem duality (aux : Aux G) (hi : Function.Involutive θ)
    (symm : ∀ x y : G, ∃ t, θ (t*x) = (t*x)⁻¹ ∧ θ (t*y) = (t*y)⁻¹)
    (ia : A.Irred) (aa : A.Admissible) :
    A.dual.IsIso (A.pull θ) := by
  obtain ⟨id,ad⟩ := aux.dual A ia aa
  obtain ⟨ip,ap⟩ := aux.pull A θ hi ia aa
  refine Pair.diagonal ⟨hi,id,ip,ad,ap,A.eval,eval_nz id,?_⟩ aux symm
  intro g x y
  change A.eval (A.dual.ρ g x) (A.ρ (θ (θ g)) y) = _
  rw [hi g, SmRep.eval_ρ, ← A.ρ_mul, inv_mul_cancel, A.ρ_one]

public theorem unique (aux : Aux G)
    (symm : ∀ x y : G, ∃ t, θ (t*x) = (t*x)⁻¹ ∧ θ (t*y) = (t*y)⁻¹)
    {S : Set G} {χ : G → ℂ} (h : Criterion θ S χ)
    (ia : A.Irred) (aa : A.Admissible)
    {f l : A →ₗ[ℂ] ℂ} (hf : Eigen S χ A f) (hf' : f ≠ 0) (hl : Eigen S χ A l) :
    ∃ c : ℂ, l = c • f := by
  by_cases hl' : l = 0
  · exact ⟨0, by rw [zero_smul, hl']⟩
  obtain ⟨e⟩ := duality aux h.invol symm ia aa
  have ne : Nonempty (Pair θ A A) := by
    refine ⟨⟨h.invol,ia,ia,aa,aa,(A.eval.comp e.symm.toLinearMap).flip,?_,?_⟩⟩
    · obtain ⟨y,x,n⟩ := eval_nz (aux.dual _ ia aa).1
      obtain ⟨y,rfl⟩ := e.symm.surjective y
      exact ⟨x,y,n⟩
    · intro g x y
      change A.eval (e.symm ((A.pull θ).ρ g y)) _ = _
      rw [e.symm.comm, SmRep.eval_ρ, ← A.ρ_mul, inv_mul_cancel, A.ρ_one]
      rfl
  obtain ⟨d,hd⟩ := ne.some.exists_iso h hl hl' hf hf'
  obtain ⟨c,hc⟩ := aux.schur A ia aa d
  exact ⟨c, LinearMap.ext fun x => by rw [← hd, hc, map_smul]; rfl⟩

end OAI.RepresentationTheory.Langlands.GK
