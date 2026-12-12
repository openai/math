module

public import OAI.NumberTheory.Transcendence.Geo.PD.ProbeAPI
public import OAI.NumberTheory.Transcendence.Geo.Betti.PullH
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmBetti
public import OAI.NumberTheory.Transcendence.Geo.An.Set
import OAI.NumberTheory.Transcendence.Geo.PD.PairPull
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Lefschetz.AnCart
import OAI.NumberTheory.Transcendence.Geo.Betti.Interior
import OAI.NumberTheory.Transcendence.Geo.Betti.Point
import Mathlib.Analysis.Convex.Contractible

/-! # Projective line and multiplicative group

We identify `H¹(Gm)` with `H²(P¹)` by the boundary for
`(A¹,Gm)`, excision to `(P¹,P¹−0)`, and forgetting support.
In particular, both are a copy of the coefficient ring.

See also `Deep.ProjectiveLine.Compactification`; the embeddings of
`A1` and `Gm` into the line there are (by definition) the underlying
maps of the first chart and of the composite with `Gm.toA1` here.
-/

@[expose] public section
noncomputable section

open CategoryTheory Set OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace AlgebraicGeometry.SFT

/-! ## Two charts -/

section

variable (k : Type) [CommRing k]

def plineChart (i : Fin 2) : A1 k ⟶ pline (Sp k) :=
  ⟨ProjectiveLine.ofPoly k i, ProjectiveLine.ofPoly_π ..⟩

instance (i : Fin 2) : IsOpenImmersion (plineChart k i).hom :=
  inferInstanceAs (IsOpenImmersion (ProjectiveLine.ofPoly k i))

lemma opensRange_plineChart (i : Fin 2) :
    (plineChart k i).hom.opensRange = ProjectiveLine.chart (Sp k) i :=
  ProjectiveLine.opensRange_ofPoly ..

lemma range_plineChart (i : Fin 2) :
    range (plineChart k i).hom = (ProjectiveLine.chart (Sp k) i : Set (ProjectiveLine (Sp k))) :=
  ProjectiveLine.range_ofPoly ..

lemma or_mem_range_plineChart (x : (pline (Sp k)).X) :
    x ∈ range (plineChart k 0).hom ∨ x ∈ range (plineChart k 1).hom := by
  rw [range_plineChart, range_plineChart]
  obtain ⟨i, hi⟩ := ProjectiveLine.exists_mem_chart x
  fin_cases i
  · exact .inl hi
  · exact .inr hi

lemma thomPair_plineChart :
    ThomPair (plineZero (Sp k)) (plineChart k 1) 1 where
  closed := inferInstance
  openImm := inferInstance
  range := by
    rw [range_plineChart]
    change _ = (Set.range (ProjectiveLine.zero _))ᶜ
    rw [ProjectiveLine.range_zero, compl_compl]
  smooth := inferInstance
  smooth_closed := inferInstanceAs (Smooth (𝟙 _))
  codim := by intro; rw [rdim_pline, rdim_base, zero_add]

/-- Reciprocal-coordinate map. -/
def plineOverlap : Gm k ⟶ A1 k :=
  A1.ofCoord ↑((Gm.coord k)⁻¹)

open ProjectiveLine in
lemma pline_overlap_comm :
    Gm.toA1 k ≫ plineChart k 0 = plineOverlap k ≫ plineChart k 1 := by
  apply Hom.ext
  change _ ≫ ofPoly k 0 = _ ≫ ofPoly k 1
  rw [comp_ofPoly, comp_ofPoly, mk_eq_iff zero_ne_one]
  refine ⟨(Gm.toA1 k).over.trans (plineOverlap k).over.symm, ?_⟩
  change (Gm.toA1 k).hom.appTop (A1.coord k) * (plineOverlap k).hom.appTop (A1.coord k) = _
  rw [Gm.toA1_coord, plineOverlap, A1.ofCoord_coord, Units.mul_inv]

lemma pline_overlap :
    IsPullback (Gm.toA1 k) (plineOverlap k) (plineChart k 0) (plineChart k 1) := by
  apply isPullback_of_hom
  exact (IsOpenImmersion.isPullback _ _ _ _ (congrArg Hom.hom (pline_overlap_comm k))
    (by rw [Gm.opensRange_toA1, opensRange_plineChart]
        exact ProjectiveLine.preimage_ofPoly _ zero_ne_one)).flip

lemma pline_zero_sq :
    IsPullback (A1.sectionOf (0 : k)) (𝟙 _) (plineChart k 0) (plineZero _) := by
  have := mono_of_hom (plineChart k 0)
  have hw : A1.sectionOf (0 : k) ≫ plineChart k 0 = plineZero _ := by
    apply Hom.ext
    change _ ≫ ProjectiveLine.ofPoly k 0 = _
    rw [ProjectiveLine.comp_ofPoly]
    change ProjectiveLine.mk _ (_ ≫ (A1 k).π)
      ((A1.sectionOf (0 : k)).hom.appTop (A1.coord k)) = _
    rw [Hom.over, A1.sectionOf_coord, map_zero]
    rfl
  refine .mk' (by rw [hw, Category.id_comp]) (by simp) ?_
  intro T f g w
  exact ⟨g, (cancel_mono (plineChart k 0)).mp (by rw [Category.assoc, hw, w]),
    Category.comp_id _⟩

lemma thomPair_toA1 : ThomPair (A1.sectionOf (0 : k)) (Gm.toA1 k) 1 :=
  (thomPair_plineChart k).of_pullback_smooth (pline_zero_sq k) (pline_overlap k)

end

variable {k : Type} [CommRing k] (s : (Sp k).pt ℂ)

lemma pline_chart_cover (y : (pline (Sp k)).pt s) :
    y ∈ range ((plineChart k 0).an s) ∨ y ∈ range ((plineChart k 1).an s) := by
  rw [Hom.range_an, Hom.range_an]
  exact or_mem_range_plineChart k y.1.support

/-! ## The projective-line comparison -/

namespace PlineH

variable (R : Type) [Ring R]

lemma subsingleton_A1 (i : ℤ) (hi : i ≠ 0) :
    Subsingleton (cohom R ((A1 k).pt s) i) :=
  have : ContractibleSpace ((A1 k).pt s) := (A1.anHomeomorph s).contractibleSpace
  cohom_subsingleton_contractible hi

def boundary :
    cohom R ((Gm k).pt s) 1 ≃ₗ[R] relCohom R ((Gm.toA1 k).an s) 2 :=
  LinearEquiv.ofBijective (δH R _ rfl) <|
    let e := Cx.fiber.les (pull R ((Gm.toA1 k).an s))
    ⟨Cx.inj_of_exact_zero (e.right rfl) (subsingleton_A1 _ _ _ (by decide)),
     Cx.surj_of_exact_zero (e.left rfl) (subsingleton_A1 _ _ _ (by decide))⟩

def forgetSupport :
    relCohom R ((plineChart k 1).an s) 2 ≃ₗ[R]
    cohom R ((pline (Sp k)).pt s) 2 :=
  LinearEquiv.ofBijective (πH R _ _) <|
    let e := Cx.fiber.les (pull R ((plineChart k 1).an s))
    ⟨Cx.inj_of_exact_zero (e.left (show (1 : ℤ) + 1 = 2 from rfl)) (subsingleton_A1 _ _ _ (by decide)),
     Cx.surj_of_exact_zero (e.mid 2) (subsingleton_A1 _ _ _ (by decide))⟩

lemma excise_bijective (n : ℤ) :
    Function.Bijective (relPullH R _ _ _ _ (an_comm s (pline_overlap k).w) n) :=
  relPull_opens _ _ _ _ (topCart_pt (isPullback_hom (pline_overlap k)) s)
    (Hom.isOpenEmbedding_an ..) (Hom.isOpenEmbedding_an ..)
    (fun y => (pline_chart_cover s y).symm) n

def excise (n : ℤ) :
    relCohom R ((plineChart k 1).an s) n ≃ₗ[R]
    relCohom R ((Gm.toA1 k).an s) n :=
  LinearEquiv.ofBijective _ (excise_bijective s R n)

/-- Comparison by boundary, excision, and forgetting support. -/
def ofGm :
    cohom R ((Gm k).pt s) 1 ≃ₗ[R] cohom R ((pline (Sp k)).pt s) 2 :=
  boundary s R ≪≫ₗ (excise s R 2).symm ≪≫ₗ forgetSupport s R

lemma ofGm_of_boundary {x y}
    (h : excise s R 2 y = boundary s R x) :
    ofGm s R x = forgetSupport s R y := by
  rw [ofGm, LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← h,
      LinearEquiv.symm_apply_apply]

def loopEquiv :
    cohom R ((Gm k).pt s) 1 ≃ₗ[R] R where
  __ := Gm.bettiEquiv s
  map_smul' := Gm.bettiEquiv_smul

/-- Generator normalized through the Gm loop. -/
def generator :
    R ≃ₗ[R] cohom R ((pline (Sp k)).pt s) 2 :=
  (loopEquiv s R).symm ≪≫ₗ ofGm s R

lemma boundary_apply (x) :
    boundary s R x = δH R ((Gm.toA1 k).an s) rfl x := rfl

lemma forgetSupport_apply (x) :
    forgetSupport s R x = πH R ((plineChart k 1).an s) 2 x := rfl

lemma excise_apply (n : ℤ) (x) :
    excise s R n x =
      relPullH R _ _ _ _ (an_comm s (pline_overlap k).w) n x := rfl

lemma loopEquiv_apply (x) : loopEquiv s R x = Gm.bettiEquiv s x := rfl

variable {R} {R' : Type} [Ring R'] (φ : R →+ R')

lemma boundary_post (x) :
    boundary s R' ((Betti.post _ φ).H 1 x) =
      (relPost _ φ).H 2 (boundary s R x) :=
  (relPost_δ _ φ rfl x).symm

lemma forgetSupport_post (x) :
    forgetSupport s R' ((relPost _ φ).H 2 x) =
      (Betti.post _ φ).H 2 (forgetSupport s R x) := by
  rw [forgetSupport_apply, forgetSupport_apply, πH_apply, πH_apply,
    ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← Cx.Hom.comp_H]
  rfl

lemma excise_post (n : ℤ) (x) :
    excise s R' n ((relPost _ φ).H n x) =
      (relPost _ φ).H n (excise s R n x) := by
  rw [excise_apply, excise_apply, relPullH_apply, relPullH_apply,
    ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, ← Cx.Hom.comp_H, relPost_relPull]

lemma ofGm_post (x) :
    ofGm s R' ((Betti.post _ φ).H 1 x) =
      (Betti.post _ φ).H 2 (ofGm s R x) := by
  obtain ⟨y, hy⟩ := (excise s R 2).surjective (boundary s R x)
  rw [ofGm_of_boundary _ _ hy, ← forgetSupport_post]
  apply ofGm_of_boundary
  rw [excise_post, hy, boundary_post]

lemma loopEquiv_post (x) :
    loopEquiv s R' ((Betti.post _ φ).H 1 x) = φ (loopEquiv s R x) :=
  Gm.bettiEquiv_post ..

lemma generator_post (r) :
    generator s R' (φ r) =
      (Betti.post _ φ).H 2 (generator s R r) := by
  rw [generator, generator, LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← ofGm_post]
  apply congrArg
  exact (loopEquiv s R').injective (by rw [LinearEquiv.apply_symm_apply, loopEquiv_post,
    LinearEquiv.apply_symm_apply])

end PlineH

/-! ## Connectedness -/

lemma pline_pathConnected : PathConnectedSpace ((pline (Sp k)).pt s) := by
  have : ContractibleSpace ((A1 k).pt s) := (A1.anHomeomorph s).contractibleSpace
  let z := ((Gm.toA1 k ≫ plineChart k 0).an s) (Gm.onePt s)
  suffices h : ∀ y, Joined y z from ⟨⟨z⟩, fun x y => (h x).trans (h y).symm⟩
  intro y
  rcases pline_chart_cover s y with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · unfold z
    rw [comp_an, ContinuousMap.comp_apply]
    exact ⟨(PathConnectedSpace.somePath _ _).map ((plineChart k 0).an s).continuous⟩
  · unfold z
    rw [pline_overlap_comm, comp_an, ContinuousMap.comp_apply]
    exact ⟨(PathConnectedSpace.somePath _ _).map ((plineChart k 1).an s).continuous⟩

lemma probe_pathConnected (a : ℕ) : PathConnectedSpace ((probe (Sp k) a).pt s) := by
  induction a with
  | zero =>
    change PathConnectedSpace ((base (Sp k)).pt s)
    exact ⟨⟨basePt s⟩, fun x y => by rw [Subsingleton.elim x y]⟩
  | succ n ih =>
    have := pline_pathConnected s
    let e := (prodPtHomeo (pline (Sp k)) (probe (Sp k) n) s).symm
    exact e.surjective.pathConnectedSpace e.continuous

end AlgebraicGeometry.SFT
