module

public import OAI.NumberTheory.Transcendence.Geo.PD.DualB
public import OAI.NumberTheory.Transcendence.Geo.PD.Diagonal
public import OAI.NumberTheory.Transcendence.Geo.PD.GaugeTheta
import OAI.NumberTheory.Transcendence.Geo.PD.ProbeClass
import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty

/-!
# Diagonal and graph classes with support

Work with a duality pair `b : D ⟶ X`, `j : U ⟶ X`.
We compare three classes:

* On `U × X`, with graph support.
* Its restriction on `U × U` with diagonal support, which
  determines it. This is the elementary orientation class
  and gives us control over all gauge actions.
* Its image on `U × (X, D)`, the coevaluation class.

In particular this works also for singular compactifications.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

variable {S : Scheme.{0}} {D X U : SFT S}

namespace AlgebraicGeometry.SFT

/-- Graph of a morphism. -/
def Hom.grMap (j : U ⟶ X) : U ⟶ U.prod X := pair (𝟙 U) j

lemma Hom.grMap_id (X : SFT S) : Hom.grMap (𝟙 X) = X.diag := rfl

namespace Hom

variable (j : U ⟶ X)

lemma grMap_fst : j.grMap ≫ U.fst X = 𝟙 U := pair_fst ..

lemma grMap_snd : j.grMap ≫ U.snd X = j := pair_snd ..

instance : IsClosedImmersion j.grMap.hom := by
  have : IsClosedImmersion (j.grMap.hom ≫ (U.fst X).hom) := by
    rw [← comp_hom, grMap_fst, id_hom]
    infer_instance
  exact IsClosedImmersion.of_comp _ (U.fst X).hom

variable [IsLocallyNoetherian S]

lemma exists_offLift (i : U ⟶ X) [IsClosedImmersion i.hom] (f : D ⟶ X)
    (h : ∀ x y, i.hom x ≠ f.hom y) :
    ∃ g, g ≫ i.offImm = f := by
  refine ⟨f.openLift _ ?_, openLift_imm ..⟩
  intro y _
  have he : f.hom y ∈ range i.offImm.hom := by
    rw [i.truePair_offImm.range]
    rintro ⟨x,hx⟩
    exact h x y hx
  rwa [offImm, openImm_hom, Scheme.Opens.range_ι] at he

abbrev grOff := j.grMap.offImm

lemma grOff_rel {b : D ⟶ X} (p : TruePair b j) :
    ∃ g, g ≫ j.grOff = prodMap (𝟙 U) b := by
  refine exists_offLift _ _ (fun x y e => ?_)
  have h := congrArg (U.snd X).hom e
  rw [← Scheme.Hom.comp_apply, ← comp_hom, grMap_snd,
    ← Scheme.Hom.comp_apply, ← comp_hom, prodMap_snd, comp_hom, Scheme.Hom.comp_apply] at h
  exact disjoint_left.mp p.disjoint_range (mem_range_self x) ⟨_, h.symm⟩

lemma grOff_diag [IsOpenImmersion j.hom] :
    ∃ g, g ≫ j.grOff = U.diagOff ≫ prodMap (𝟙 U) j := by
  have h : j.grMap = U.diag ≫ prodMap (𝟙 U) j := by
    apply prod_ext
    · rw [grMap_fst, Category.assoc, prodMap_fst, Category.comp_id]
      exact U.diag_fst.symm
    · rw [grMap_snd, Category.assoc, prodMap_snd, ← Category.assoc]
      erw [U.diag_snd, Category.id_comp]
  refine exists_offLift _ _ (fun x y e => ?_)
  rw [h, comp_hom, comp_hom, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at e
  have hy := (prodMap (𝟙 U) j).hom.isOpenEmbedding.injective e
  exact U.range_diagOff.le (mem_range_self y) ⟨x, hy⟩

end Hom

variable (s : S.pt ℂ)

lemma Hom.prodPtHomeo_grMap (j : U ⟶ X) (x : U.pt s) :
    prodPtHomeo U X s (j.grMap.an s x) = (x, j.an s x) := by
  apply Prod.ext
  · change (U.fst X).an s _ = x
    rw [← ContinuousMap.comp_apply, ← comp_an, grMap_fst, id_an]
    rfl
  · change (U.snd X).an s _ = _
    rw [← ContinuousMap.comp_apply, ← comp_an, grMap_snd]

lemma Hom.preimage_graphSet (j : U ⟶ X) :
    prodPtHomeo U X s ⁻¹' graphSet (j.an s) = range (j.grMap.an s) := by
  refine Set.ext fun x => ⟨fun hx => ⟨(prodPtHomeo U X s x).1, ?_⟩, ?_⟩
  · apply (prodPtHomeo U X s).injective
    rw [prodPtHomeo_grMap]
    exact Prod.ext rfl hx
  · rintro ⟨x,rfl⟩
    rw [mem_preimage, prodPtHomeo_grMap]
    rfl

lemma prodPtHomeo_diagonal (X : SFT S) :
    prodPtHomeo X X s ⁻¹' diagonal (X.pt s) = range (X.diag.an s) := by
  have h := Hom.preimage_graphSet s (𝟙 X)
  rw [id_an] at h
  exact h

variable [IsLocallyNoetherian S]

def Hom.grHomeo (j : U ⟶ X) :
    RelHomeo (j.grOff.an s) (subVal (graphSet (j.an s))ᶜ) :=
  RelHomeo.toSet (prodPtHomeo _ _ s) _ (j.grMap.truePair_offImm.open_an s).isEmbedding
    (by rw [j.grMap.truePair_offImm.range_an s, preimage_compl, j.preimage_graphSet s])

def diagHomeo (X : SFT S) :
    RelHomeo (X.diagOff.an s) (subVal (diagonal (X.pt s))ᶜ) :=
  RelHomeo.toSet (prodPtHomeo _ _ s) _ (X.diag.truePair_offImm.open_an s).isEmbedding
    (by rw [X.diag.truePair_offImm.range_an s, preimage_compl, prodPtHomeo_diagonal])

lemma thomPair_diag (X : SFT S) [Smooth X.π] (d : ℕ) (hd : ∀ x, X.π.rdim x = d) :
    ThomPair X.diag X.diagOff d := by
  refine ⟨X.diag.truePair_offImm, ?_, ?_, ?_⟩
  · change Smooth (X.prod X).π
    infer_instance
  · infer_instance
  · intro x
    exact (rdim_prod (X.diag.hom x)).trans (by rw [hd, hd, hd])

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence

open SFT

variable [IsLocallyNoetherian S]

namespace Cell

variable (s : S.pt ℂ) (R : Type) [CommRing R] (d : ℕ)

/-- Diagonal class with support. -/
def diagTheta (X : SFT S) :
    (pair X.diagOff).HB s R (2*d) :=
  relB s R (X.diagHomeo s) _ (theta R d _)

open Analytic

variable [AnRegular] [Poincare]

lemma pairB_diagTheta (X : SFT S) [Smooth X.π] (hd : ∀ x, X.π.rdim x = d) :
    pairB s R _ _ (diagTheta s R d X) = (X.thomPair_diag d hd).theta s R := by
  let f : C((X.prod X).pt s, X.pt s × X.pt s) := prodPtHomeo X X s
  have hx : PureSupport d (range (X.diag.an s)) := (X.thomPair_diag d hd).pureSupport s
  have hy : PureSupport d (diagonal (X.pt s)) :=
    .diagonal (X.bettiRegular s) (fun x => hd _ ▸ X.π.hasDim_an x)
  have ht : Transverse d _ _ f := hy.normal.transverse (X.prodPtHomeo_diagonal s)
    (fun x _ => holIsoAt_prodPtHomeo _)
  rw [diagTheta, pairB_relB, ThomPair.theta, ← hx.subPull_theta R hy ht, TruePair.supportEquiv,
    subEquiv_apply, subPull_def]
  erw [relPullH_comp_apply]
  rw [RelHomeo.pull_apply]
  exact relPullH_congr _ _ _ Subtype.val_injective rfl _

lemma swap_diagTheta (X : SFT S) [Smooth X.π] (hd : ∀ x, X.π.rdim x = d) :
    pullB s R _ (diagSwap X) (diagTheta s R d X) = diagTheta s R d X := by
  apply (pairB s R _ _).injective
  have sq : IsPullback X.diag (𝟙 X) (β_ X X).hom X.diag :=
    .of_vert_isIso ⟨by rw [X.diag_braiding, Category.id_comp]⟩
  rw [diagSwap, pairB_pullB, pairB_diagTheta s R d X hd]
  exact (X.thomPair_diag d hd).relPullH_theta (X.thomPair_diag d hd) s R sq X.diagOffSwap_diagOff.symm

variable {d} {b : D ⟶ X} {j : U ⟶ X}

section
omit [Poincare]
/-- Cohomology with graph support identified by `relB ... grHomeo`.
From this viewpoint pullback from graph support to diagonal support
is topological excision. -/
lemma pullB_gr {g} (w : U.diagOff ≫ SFT.prodMap (𝟙 U) j = g ≫ j.grOff)
    (p : PDPair b j d) (n : ℤ) (x) :
    pullB s R n (pairMap _ _ _ _ w.symm) (relB s R (j.grHomeo s) n x) =
      relB s R (U.diagHomeo s) n (subPull R _ (p.compactPair s).graph_mapsTo n x) := by
  refine pullB_relB _ _ _ _ Subtype.val_injective _ _ ?_ x
  exact (relProdHomeo s U j).sq

lemma injective_pullB_gr {g} (w : U.diagOff ≫ SFT.prodMap (𝟙 U) j = g ≫ j.grOff)
    (p : PDPair b j d) (n : ℤ) :
    Injective (pullB s R n (pairMap _ _ _ _ w.symm)) := by
  let e := relB s R (j.grHomeo s) n
  intro x y h
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  rw [pullB_gr s R w p, pullB_gr s R w p] at h
  have a := p.compactPair s
  exact congrArg e ((a.graph_near.bijective_of_eq R a.graph_preimage n).injective
    ((relB s R (U.diagHomeo s) n).injective h))

lemma pullB_gr_rel {g} (w : SFT.prodMap (𝟙 U) b ≫ 𝟙 _ = g ≫ j.grOff)
    (p : PDPair b j d) :
    let x := relB s R (j.grHomeo s) _ ((p.compactPair s).graphClass R)
    let f := (tensorSinglePairIso (prodFunctor S) U b).hom ≫ pairMap _ _ _ _ w.symm
    pullB s R _ f x = diagonalB s R b j d := by
  simp only [diagonalB, pairRightTop_symm, ← (p.compactPair s).fromSub_graphClass R]
  rw [pullS_comp_apply]
  refine congrArg _ (pullB_relB _ _ _ _ Subtype.val_injective _ _ ?_ _)
  erw [id_an]; rfl

end

lemma pullB_diagRel [Smooth X.π] (hd : ∀ x, X.π.rdim x = d) (p : PDPair b j d) :
    pullB s R _ (diagRel p.toTruePair) (diagTheta s R d X) =
      diagonalB s R b j d := by
  rw [diagonalB, pairRightTop_symm, diagRel, pullS_comp_apply]
  refine congrArg _ ?_
  let v := (j.an s).prodMap (.id (X.pt s))
  have := p.openImm
  rw [← (p.compactPair s).fromSub_graphClass R, ← (p.compactPair s).subPull_theta_diagonal R
    (fun x => hd _ ▸ X.π.hasDim_an x) (j.hom.holIsoAt_an j.over),
    subPull_def, fromSub]
  erw [relPullH_comp_apply]
  refine pullB_relB _ _ _ _ Subtype.val_injective _ _ ?_ _
  change (prodPtHomeo X X s : C(_, _)).comp ((SFT.prodMap j (𝟙 X)).an s) =
    v.comp (prodPtHomeo U X s)
  refine ContinuousMap.ext fun x => Prod.ext
    (DFunLike.congr_fun (an_comm s (prodMap_fst j (𝟙 X))) x) ?_
  have h := an_comm s (prodMap_snd j (𝟙 X))
  rw [id_an] at h
  exact DFunLike.congr_fun h x

end Cell

namespace BaseGauge

open Cell

variable {K : Type} [Field K] {s : K →+* ℂ} {D X U : SchFT K} {b : D ⟶ X} {j : U ⟶ X}
  {d : ℕ}
variable [HBFinite] [Poincare] [AnRegular]

lemma actB_diagTheta (g : BaseGauge s) [Smooth X.π] (hd : ∀ x, X.π.rdim x = d) :
    g.actB _ _ (diagTheta (Sp.pt s) ℂ d X) =
      g.chi ^ d • diagTheta (Sp.pt s) ℂ d X := by
  apply (pairB (Sp.pt s) ℂ _ _).injective
  rw [← relative_pairB, map_smul, pairB_diagTheta _ _ _ _ hd]
  exact g.relative_theta _

open scoped TensorProduct

lemma act_diagTheta (g : BaseGauge s) [Smooth X.π] (hd : ∀ x, X.π.rdim x = d) :
    let x := diagTheta (Sp.pt s) ℚ d X
    g.act _ _ (1 ⊗ₜ[ℚ] x) = g.chi ^ d • (1 ⊗ₜ[ℚ] x) :=
  g.act_pair_theta _ _ (pairB_diagTheta _ _ _ _ hd)

theorem actB_diagonalB (g : BaseGauge s) (p : PDPair b j d) :
    g.actB _ _ (diagonalB (Sp.pt s) ℂ b j d) =
      g.chi ^ d • diagonalB (Sp.pt s) ℂ b j d := by
  -- Lift back to graph support, then restrict to diagonal support.
  obtain ⟨r,wr⟩ := j.grOff_rel p.toTruePair
  erw [← pullB_gr_rel (Sp.pt s) ℂ ((Category.comp_id _).trans wr.symm) p,
    actB_pull, ← map_smul]
  refine congrArg _ ?_
  have := p.openImm
  obtain ⟨a,w⟩ := j.grOff_diag
  apply injective_pullB_gr (Sp.pt s) ℂ w.symm p
  rw [← actB_pull, map_smul, pullB_gr _ _ w.symm p,
    (p.compactPair (Sp.pt s)).subPull_graphClass]
  have := p.smooth
  exact g.actB_diagTheta p.dim

end BaseGauge
end OAI.NumberTheory.Transcendence
