module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.AffinePlot
public import OAI.NumberTheory.Transcendence.IteratedPeriods.EtalePathMatrices
public import OAI.NumberTheory.Transcendence.IteratedPeriods.BettiTransportMatrix
public import OAI.NumberTheory.Transcendence.Curves.Paths.EtalePathMap
public import OAI.NumberTheory.Transcendence.Curves.Paths.EtaleApproximation

import OAI.NumberTheory.Transcendence.Groups.Group.Basic
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtTopology

/-!
# Étale transport on a smooth affine plot

Compare étale and Betti transport after projecting a plot to the base of a
cohomology family. For an automorphism fixing the two endpoints, the ratio
of the two Galois transport matrices belongs to the Zariski closure of
the Betti loop matrices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open AlgebraicGeometry Groups Matrix Function Set Curves Curves.Paths OAI.Analysis
open scoped Matrix.Norms.Elementwise

namespace AffineLocusPlot

variable {ι κ m : Type} [Fintype ι] [Fintype κ] [DecidableEq m] [Fintype m]
  {π : κ → ι} {P : CF} {x : ι → ℂ} {U : Set (ι → ℂ)}
  {B : RationalPrincipalOpen κ} {X : CohomologyFamily B} (Q : AffineLocusPlot P x U π B)

abbrev Points := Sol (algebraMap Q.E ℂ) Q.A

def project : C(Points Q, B.domain) where
  toFun z := B.ofHom (z.toRingHom.comp Q.baseMap)
  continuous_toFun := (continuous_pi fun _ => Sol.continuous_apply _).subtype_mk _

omit [Fintype κ] in
lemma project_val (z : Points Q) : (project Q z).val = Q.coordinates z ∘ π := funext (Q.baseMap_coordinate z)

section Et
open CategoryTheory

omit [Fintype κ] in
lemma map_complexPoint (z : Points Q) :
    (Sp.map Q.baseMap).pt (solutionToComplexPoint _ _ z) = B.toPoint (project Q z) := by
  change (Sp.map _).pt (Sp.pt _) = Sp.pt (B.evaluate (B.ofHom _))
  rw [Sp.map_pt, Sp.toRingHom_pt, B.evaluate_ofHom]

variable [EtaleAnFacts] [EtalePathMatrixTheory]
  {i j k : Points Q} (ℓ : Nat.Primes)

def complexEtaleTransport (b : X.Mark m (project Q i)) (c : X.Mark m (project Q j))
    (p : EtPath (geometricPoint i) (geometricPoint j)) : GL m ℂ :=
  GeneralLinearGroup.map (Arith.Local.stdEmb ℓ)
    (X.etaleTransportMatrix ℓ b c (mapEtalePath _ (map_complexPoint Q i) (map_complexPoint Q j) p))

variable (b : X.Mark m (project Q i)) (c : X.Mark m (project Q j))
  (d : X.Mark m (project Q k))

lemma continuous_complexEtaleTransport : @Continuous _ _ _ (zariski _) (complexEtaleTransport Q ℓ b c) := by
  let := zariski (GL m ℂ)
  have cont : Continuous (GeneralLinearGroup.map (Arith.Local.stdEmb ℓ) :
      GL m ℚ_[ℓ] → GL m ℂ) :=
    Embedded.continuous _ (Embedded.regular_gl _ continuous_id)
  exact cont.comp ((X.continuous_etaleTransportMatrix ..).comp (continuous_mapEtalePath ..))

lemma complexEtaleTransport_trans (p : EtPath (geometricPoint i) (geometricPoint j)) (q : EtPath (geometricPoint j) (geometricPoint k)) :
    complexEtaleTransport Q ℓ b d (p.trans q) = complexEtaleTransport Q ℓ c d q * complexEtaleTransport Q ℓ b c p := by
  rw [complexEtaleTransport, mapEtalePath_trans _ _ (map_complexPoint Q j), X.etaleTransportMatrix_trans ℓ b c, map_mul]
  rfl

lemma complexEtaleTransport_symm (p : EtPath (geometricPoint i) (geometricPoint j)) :
    complexEtaleTransport Q ℓ c b p.symm = (complexEtaleTransport Q ℓ b c p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← complexEtaleTransport_trans, Site.FPath.trans_symm]
  exact mul_left_cancel (a := complexEtaleTransport Q ℓ b c p) (by rw [← complexEtaleTransport_trans, Site.FPath.refl_trans, mul_one])

omit [Fintype κ] [EtalePathMatrixTheory] in
lemma mapEtalePath_analytic (p : πpath i j) :
    mapEtalePath _ (map_complexPoint Q i) (map_complexPoint Q j) (etalePathOfAnalytic p) =
      Arch.path B.toPoint (p.map (project Q)) :=
  (mapEtalePath_arch (i := B.toPoint.comp (project Q)) _ (map_complexPoint Q) p).trans (Arch.path_map ..).symm

lemma complexEtaleTransport_analytic (p : πpath i j) : complexEtaleTransport Q ℓ b c (etalePathOfAnalytic p) = X.complexBettiTransport b c (p.map (project Q)) := by
  rw [complexEtaleTransport, mapEtalePath_analytic, X.etaleTransportMatrix_arch, CohomologyFamily.complexBettiTransport,
    ← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp,
    Subsingleton.elim ((Arith.Local.stdEmb ℓ).comp (algebraMap ℚ ℚ_[ℓ])) (algebraMap ℚ ℂ)]

lemma complexEtaleTransport_transportFrame (p : πpath i j) : complexEtaleTransport Q ℓ b (X.transportFrame (p.map (project Q)) b) (etalePathOfAnalytic p) = 1 := by
  rw [complexEtaleTransport, mapEtalePath_analytic, X.etaleTransportMatrix_transportFrame, map_one]

omit [Fintype κ] [EtalePathMatrixTheory] in
lemma exists_galoisEtaleLoop (σ : GalC) (h : ∀ a, σ (i a) = i a) :
    ∃ g : EtEmbedding (geometricPoint i) (geometricPoint i),
      g.hom = σ.toRingHom ∧ complexEtaleTransport Q ℓ b b g.path = X.complexTransportMatrix ℓ σ b b := by
  let g : EtEmbedding (geometricPoint i) (geometricPoint i) :=
    ⟨σ.toRingHom, by
      change Sp.map _ ≫ Sp.map i.toRingHom = Sp.map i.toRingHom
      rw [← Sp.map_comp]
      exact congrArg Sp.map (RingHom.ext h)⟩
  have hs : σ ∘ (project Q i).val = (project Q i).val := funext fun k => h _
  refine ⟨g, rfl, ?_⟩
  rw [complexEtaleTransport, mapEtalePath_embedding _ _ _ g (B.conjugateEmbedding hs) rfl, CohomologyFamily.complexTransportMatrix, X.galoisTransportMatrix_eq ℓ hs b b]

lemma galoisTransportRatio_mem_zClosure (p : πpath i j) (σ : GalC) (hi : ∀ a, σ (i a) = i a)
    (hj : ∀ a, σ (j a) = j a)
    (transportFrame : c = X.transportFrame (p.map (project Q)) b)
    {S : Set (GL m ℂ)} (h : ∀ l : πpath i i, X.complexBettiTransport b b (l.map (project Q)) ∈ S) :
    X.complexTransportMatrix ℓ σ b b * (X.complexTransportMatrix ℓ σ c c)⁻¹ ∈ zClosure S := by
  obtain ⟨g,r,eg⟩ := exists_galoisEtaleLoop Q ℓ b σ hi
  obtain ⟨k,s,ek⟩ := exists_galoisEtaleLoop Q ℓ c σ hj
  have := Q.hasAnalyticParametrizations.locallyPathConnectedSpace
  let := zariski (GL m ℂ)
  have maps : MapsTo (complexEtaleTransport Q ℓ b b) (range etalePathOfAnalytic) S :=
    forall_mem_range.mpr fun l => by rw [complexEtaleTransport_analytic]; exact h l
  have cl := maps.closure (continuous_complexEtaleTransport Q ℓ b b) (returnPath_mem_closure p g k (r.trans s.symm))
  rw [complexEtaleTransport_trans Q ℓ b b, complexEtaleTransport_trans Q ℓ b c, complexEtaleTransport_trans Q ℓ b c,
    complexEtaleTransport_symm, complexEtaleTransport_symm, eg, ek] at cl
  have one : complexEtaleTransport Q ℓ b c (etalePathOfAnalytic p) = 1 := transportFrame.symm ▸ complexEtaleTransport_transportFrame ..
  rw [one, mul_one, inv_one, one_mul] at cl
  exact cl

end Et

end AffineLocusPlot
end OAI.NumberTheory.Transcendence.IteratedPeriods
