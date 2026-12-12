module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.ArchPath
public import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize
public import OAI.NumberTheory.Transcendence.Curves.Paths.GalRel

/-!
# From profinite topological paths to étale paths

A continuous map into the complex points of a scheme sends a profinite
path to an étale path. On affine schemes this construction agrees with
transport in finite étale fibers, and conjugate paths give compatible
maps between the conjugate fibers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Paths

open AlgebraicGeometry Curves

variable [EtaleAnFacts] {T U : Type} [TopologicalSpace T] [TopologicalSpace U]
  {X : Scheme.{0}} {x y : T}

/-- Send a profinite path to the étale site of a complex scheme. -/
def etalePathOfProPath (f : C(T, X.pt ℂ)) (p : ProPath x y) :
    EtPath (Arch.via f x) (Arch.via f y) :=
  (Arch.via f).sendPath p.sitePath

lemma continuous_etalePathOfProPath (f : C(T, X.pt ℂ)) :
    Continuous (etalePathOfProPath (x := x) (y := y) f) :=
  (Arch.via f).continuous_sendPath.comp ProPath.continuous_sitePath

lemma etalePathOfProPath_of (f : C(T, X.pt ℂ)) (p : πpath x y) :
    etalePathOfProPath f (.of p) = Arch.path f p := by
  rw [etalePathOfProPath, ProPath.sitePath_of]
  rfl

lemma etalePathOfProPath_map (g : C(T, U)) (f : C(U, X.pt ℂ)) (p : ProPath x y) :
    etalePathOfProPath f (p.map g) = etalePathOfProPath (f.comp g) p := by
  induction p using ProPath.induction with
  | closed =>
    exact isClosed_eq ((continuous_etalePathOfProPath _).comp (ProPath.continuous_map _))
      (continuous_etalePathOfProPath _)
  | of => rw [ProPath.map_of, etalePathOfProPath_of, etalePathOfProPath_of, Arch.path_map]

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
    {ι ι' : k →+* ℂ} {u v : Sol ι R} {u' v' : Sol ι' R}

/-- View a solution over a fixed embedding as a complex point of the affine scheme. -/
def complexAffinePoint : C(Sol ι R, (Sp R).pt ℂ) where
  toFun w := Sp.pt w.toRingHom
  continuous_toFun := Sp.continuous_pt_iff.mpr (fun _ => Sol.continuous_apply _)

/-- Identify the fiber of a finite étale algebra with solutions at the corresponding point. -/
def affineFiberEquiv (A : FinEt k R) (w : Sol ι R) :
    A.Fiber w ≃ Sol (Arch.via complexAffinePoint w).rv A :=
  EtSite.solCast (OverPoint.rv_ofRing _).symm

variable [ConnectedSpace (PrimeSpectrum R)]

lemma etalePathOfProPath_affine_transport (A : FinEt k R) (p : ProPath u v) (a : A.Fiber u) :
    (etalePathOfProPath complexAffinePoint p).trSol (affineFiberEquiv A u a) =
      affineFiberEquiv A v (A.tr p a) := by
  generalize e : A.tr p a = b
  obtain ⟨⟨s, rfl⟩, rfl⟩ := (A.fiberEquiv u).surjective a
  obtain ⟨⟨t, rfl⟩, rfl⟩ := (A.fiberEquiv v).surjective b
  obtain ⟨q, hq⟩ := (A.tr_eq_iff ..).mp e
  have q' : ∃ q : ProPath s t, q.map (A.proj ι) = p := ⟨q, hq⟩
  obtain ⟨q', rfl⟩ := q'
  let F := complexAffinePoint.comp (A.proj ι)
  let sec (w : Sol ι A) : Sol (Arch.via F w).rv A :=
    affineFiberEquiv A _ (A.fiberEquiv _ ⟨w, rfl⟩)
  rw [etalePathOfProPath_map]
  change (etalePathOfProPath F q').trSol (sec s) = sec t
  rw [Site.FPath.trSol, etalePathOfProPath, Geom.sendPath_tr]
  exact q'.sitePath.tr_global _ (Arch.global_sol F sec (fun a => Sol.continuous_apply _))

private lemma ext_etalePath_of_affineFiberEquiv
    {g j : EtPath (Arch.via complexAffinePoint u) (Arch.via complexAffinePoint v')}
    (e : ∀ (A : FinEt k R) (a : A.Fiber u),
      g.trSol (affineFiberEquiv A u a) = j.trSol (affineFiberEquiv A u a)) : g = j := by
  by_contra h
  obtain ⟨B, _, _, _, _, b, hb⟩ :=
    g.nhds_basis_sol (isOpen_compl_singleton.mem_nhds (show g ∈ {j}ᶜ from h))
  obtain ⟨a, rfl⟩ := (affineFiberEquiv (FinEt.of k R B) u).surjective b
  exact hb j (e _ a).symm rfl

variable {σ : Gal(ℂ/ℚ)}

private lemma embedding_transport_eq_affineFiberEquiv
    (i : EtEmbedding (Arch.via complexAffinePoint u) (Arch.via complexAffinePoint u'))
    (hi : ∀ z : ℂ, i.hom z = σ z) (h : Sol.Conj σ u u')
    (A : FinEt k R) (a : A.Fiber u) :
    i.path.trSol (affineFiberEquiv A u a) = affineFiberEquiv A u' (Sol.conj σ h a) :=
  Sol.ext fun x => (i.path_trSol _ x).trans (hi _)

lemma etalePathOfProPath_trans_embedding_of_galRel {p : ProPath u v} {q : ProPath u' v'}
    (h : ProPath.GalRel σ p q)
    (i : EtEmbedding (Arch.via complexAffinePoint u) (Arch.via complexAffinePoint u'))
    (j : EtEmbedding (Arch.via complexAffinePoint v) (Arch.via complexAffinePoint v'))
    (hi : ∀ z : ℂ, i.hom z = σ z) (hj : ∀ z : ℂ, j.hom z = σ z) :
    (etalePathOfProPath complexAffinePoint p).trans j.path =
      i.path.trans (etalePathOfProPath complexAffinePoint q) := by
  refine ext_etalePath_of_affineFiberEquiv fun A a => ?_
  rw [Site.FPath.trSol_trans, Site.FPath.trSol_trans, Equiv.trans_apply, Equiv.trans_apply,
    etalePathOfProPath_affine_transport, embedding_transport_eq_affineFiberEquiv i hi h.source,
    embedding_transport_eq_affineFiberEquiv j hj h.target, etalePathOfProPath_affine_transport,
    h.tr_conj]

end OAI.NumberTheory.Transcendence.Curves.Paths
