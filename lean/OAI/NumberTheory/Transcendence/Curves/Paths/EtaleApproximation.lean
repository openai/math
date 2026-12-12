module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.ArchPath
public import OAI.NumberTheory.Transcendence.Curves.Paths.Covering

import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.An.SolEquiv
import OAI.NumberTheory.Transcendence.Curves.Paths.GalExists
import OAI.NumberTheory.Transcendence.Curves.Cover.Analytic

/-!
# Approximating étale return paths by analytic loops

Consider an affine variety, a path between two complex points, and étale
embeddings at the endpoints with the same action on the complex residue
field. The return loop formed using the path and the two embeddings lies in
the closure of the analytic loops. The proof compares path components on
each finite étale cover by conjugating its complex points.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Paths

open AlgebraicGeometry CategoryTheory Curves Site EtSite
open scoped TensorProduct

variable {K R A : Type} [Field K] [CommRing R] [CommRing A] [Algebra K R] {i : K →+* ℂ}

/-! ## Conjugating connectivity -/

private lemma exists_idempotent_of_isClopen [Algebra.FiniteType K R] [IsAlgClosed K]
    {U : Set (Sol i R)} (h : IsClopen U) :
    ∃ e : R, IsIdempotentElem e ∧ ∀ z : Sol i R, z e ≠ 0 ↔ z ∈ U := by
  let π := Sp.map (algebraMap K R)
  have : LocallyOfFiniteType π := (HasRingHomProperty.Spec_iff
    (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr ‹_›)
  obtain ⟨V,hv,w⟩ := π.clopen_of_an (Sp.pt i)
    (h.preimage (Sol.ptHomeo i R).symm.continuous)
  obtain ⟨e,he,rfl⟩ := PrimeSpectrum.isClopen_iff.mp hv
  refine ⟨e, he, fun z => ?_⟩
  rw [← (Sol.ptHomeo i R).symm_apply_apply z, ← Set.mem_preimage, ← w,
    (Sol.ptHomeo i R).symm_apply_apply z]
  change _ ↔ z.pt.support ∈ PrimeSpectrum.basicOpen _
  rw [Sp.complex_support_mem, Sol.toRingHom_pt]
  rfl

private lemma joined_of_conjugation [Algebra.FiniteType K R] (σ : ℂ →+* ℂ)
    {j : K →+* ℂ} [LocallyPathConnectedSpace (Sol j R)]
    {x y : Sol i R} {x' y' : Sol j R}
    (hx : ∀ a, σ (x a) = x' a) (hy : ∀ a, σ (y a) = y' a)
    (h : Joined x y) :
    Joined x' y' := by
  let := i.toAlgebra
  have : j = σ.comp (algebraMap K ℂ) :=
    RingHom.ext fun a => (x'.commutes a).symm.trans (by rw [← hx, x.commutes]; rfl)
  subst j
  let incl : Sol i R → Sol (RingHom.id ℂ) (ℂ ⊗[K] R) := Sol.extendTensor (σ := RingHom.id ℂ) (R := K)
  have hj : Joined (incl x) (incl y) := ⟨h.somePath.map Sol.tensorHomeomorph.symm.continuous⟩
  let restrictSolution : Sol σ (ℂ ⊗[K] R) → Sol (σ.comp (algebraMap K ℂ)) R := Sol.restrictTensor
  obtain ⟨a,ha,cut⟩ := exists_idempotent_of_isClopen
    ((IsClopen.pathComponent x').preimage (show Continuous restrictSolution from Sol.tensorHomeomorph.continuous))
  have eval (u : Sol i R) (v : Sol (σ.comp (algebraMap K ℂ)) R)
      (e : ∀ b, σ (u b) = v b) :
      σ (incl u a) ≠ 0 ↔ Joined x' v := by
    have eq : restrictSolution ((incl u).map σ) = v := by
      apply Sol.ext; intro b
      change σ (incl u (1 ⊗ₜ[K] b)) = _
      rw [Sol.extendTensor_tmul, map_one, one_mul, e]
    rw [← eq]
    exact cut ((incl u).map σ)
  rw [← eval y _ hy, ← Curves.idempotent_eq_of_joined hj a ha, eval x _ hx]

variable [EtaleAnFacts]

/-- Regard an affine complex solution as a point of the analytification. -/
@[expose] public def solutionToComplexPoint (i : K →+* ℂ) (R : Type) [CommRing R] [Algebra K R] :
    C(Sol i R, (Sp R).pt ℂ) :=
  ⟨fun x => Sp.pt x.toRingHom, Sp.continuous_pt_iff.mpr Sol.continuous_apply⟩

public abbrev geometricPoint (x : Sol i R) := Arch.via (solutionToComplexPoint i R) x

variable {x y : Sol i R}

public theorem geometricPoint_residueMap : (geometricPoint x).rv = x.toRingHom := Sp.pre_map _

public abbrev etalePathOfAnalytic (p : πpath x y) : EtPath (geometricPoint x) (geometricPoint y) :=
  Arch.path (solutionToComplexPoint i R) p

variable [Algebra R A] [Algebra K A] [IsScalarTower K R A]

section Et
variable (R A)
private abbrev restrictSolution : Sol i A → Sol i R := Sol.restrict R

variable {R}
private def analyticFiberEquiv (x : Sol i R) : Pfiber (restrictSolution R A) x ≃ Sol (geometricPoint x).rv A where
  toFun s := ((Sol.restrictFiberEquiv A x) s).ofEq geometricPoint_residueMap.symm
  invFun s := (Sol.restrictFiberEquiv A x).symm (s.ofEq geometricPoint_residueMap)
  left_inv _ := rfl
  right_inv _ := rfl

variable {A}
private abbrev totalSpacePoint (s : Sol (geometricPoint x).rv A) : Sol i A := ((analyticFiberEquiv A x).symm s).val

variable [ConnectedSpace (PrimeSpectrum R)] [Algebra.Etale R A] [Module.Finite R A]

omit [EtaleAnFacts] [ConnectedSpace (PrimeSpectrum R)] in
private lemma isCoveringMap_restrictSolution : IsCoveringMap (restrictSolution (i := i) R A) := Sol.isCoveringMap_restrict _

private lemma trSol_eq_analyticMonodromy (p : πpath x y) (s : Pfiber (restrictSolution R A) x) :
    (etalePathOfAnalytic p).trSol (analyticFiberEquiv A x s) = analyticFiberEquiv A y (isCoveringMap_restrictSolution.monodromy p s) := by
  generalize e : isCoveringMap_restrictSolution.monodromy p s = t
  obtain ⟨u,hu⟩ := s
  obtain ⟨v,hv⟩ := t
  change restrictSolution R A u = x at hu
  change restrictSolution R A v = y at hv
  subst x y
  obtain ⟨q,hq⟩ := (Covering.monodromy_eq_iff isCoveringMap_restrictSolution ..).mp e
  simp at hq
  rw [← hq, etalePathOfAnalytic, Arch.path_map]
  exact Arch.path_trSol ((solutionToComplexPoint i R).comp ⟨restrictSolution R A,isCoveringMap_restrictSolution.continuous⟩) q
    (fun z => analyticFiberEquiv A (restrictSolution R A z) ⟨z,rfl⟩) Sol.continuous_apply


private lemma joined_iff_exists_analyticTransport (s : Sol (geometricPoint x).rv A) (t : Sol (geometricPoint y).rv A) :
    Joined (totalSpacePoint s) (totalSpacePoint t) ↔ ∃ p : πpath x y, (etalePathOfAnalytic p).trSol s = t := by
  obtain ⟨u,rfl⟩ := (analyticFiberEquiv A x).surjective s
  obtain ⟨v,rfl⟩ := (analyticFiberEquiv A y).surjective t
  change Joined u.val v.val ↔ _
  rw [← Covering.exists_monodromy_eq isCoveringMap_restrictSolution u v]
  simp only [trSol_eq_analyticMonodromy, EmbeddingLike.apply_eq_iff_eq]

end Et

/-! ## Approximation

For paths g, h from field automorphisms with the *same* action on ℂ,
and p an analytic path, we show the return loop

`p ; h⁻¹ ; p⁻¹ ; g`

is approximately analytic, using conjugation on path components of
finite étale covers. In fact it suffices that g, h are induced by
étale embeddings with the same underlying field endomorphism.
-/

private def analyticLoopSubgroup (x : Sol i R) : Subgroup (EtPath (geometricPoint x) (geometricPoint x)) where
  carrier := Set.range etalePathOfAnalytic
  one_mem' := ⟨.refl x, Arch.path_refl _⟩
  mul_mem' := by
    rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    exact ⟨q.trans p, Arch.path_trans ..⟩
  inv_mem' := by
    rintro _ ⟨p,rfl⟩
    exact ⟨p.symm, Arch.path_symm ..⟩

/-- The return loop formed by the two embeddings and the analytic path can be
approximated by analytic loops. -/
public theorem returnPath_mem_closure
    [Algebra.FiniteType K R] [ConnectedSpace (PrimeSpectrum R)]
    [LocallyPathConnectedSpace (Sol i R)]
    (p : πpath x y) (g : EtEmbedding (geometricPoint x) (geometricPoint x)) (h : EtEmbedding (geometricPoint y) (geometricPoint y))
    (eq : (g.hom : ℂ →+* ℂ) = h.hom) :
    (((etalePathOfAnalytic p).trans h.path.symm).trans (etalePathOfAnalytic p).symm).trans g.path ∈ closure (Set.range etalePathOfAnalytic) := by
  refine EtSite.mem_closure (analyticLoopSubgroup x) _ ?_
  intro B _ _ _ _ s hs
  let : Algebra K B := Algebra.compHom B (algebraMap K R)
  have : IsScalarTower K R B := .of_algebraMap_eq' rfl
  have : Algebra.FiniteType K B := .trans (S := R) inferInstance inferInstance
  have : LocallyPathConnectedSpace (Sol i B) :=
    Covering.locallyPath_of_localHomeomorph (isCoveringMap_restrictSolution (R := R)).isLocalHomeomorph

  let t := (etalePathOfAnalytic p).trSol s
  let u := h.path.symm.trSol t
  let v := (etalePathOfAnalytic p).symm.trSol u
  let w := g.path.trSol v
  have e : h.path.trSol u = t := by simp [u]
  have j : Joined (totalSpacePoint s) (totalSpacePoint t) := (joined_iff_exists_analyticTransport ..).mpr ⟨p,rfl⟩
  have k : Joined (totalSpacePoint u) (totalSpacePoint v) :=
    (joined_iff_exists_analyticTransport ..).mpr ⟨p.symm, by rw [etalePathOfAnalytic, Arch.path_symm]⟩
  have l : Joined (totalSpacePoint t) (totalSpacePoint w) := by
    rw [← e]
    refine joined_of_conjugation h.hom (fun a => (h.path_trSol u a).symm) ?_ k
    intro a
    exact (DFunLike.congr_fun eq.symm (v a)).trans (g.path_trSol v a).symm
  obtain ⟨q,hq⟩ := (joined_iff_exists_analyticTransport ..).mp (j.trans l)
  simp only [FPath.trSol_trans, Equiv.trans_apply]
  exact hq.symm.trans (hs _ ⟨q,rfl⟩)

end OAI.NumberTheory.Transcendence.Curves.Paths
