module

public import OAI.NumberTheory.Transcendence.Geo.Ncf.GM
public import OAI.NumberTheory.Transcendence.Geo.Ncf.SiteFacts
import OAI.NumberTheory.Transcendence.Geo.Ncf.Strict
import OAI.NumberTheory.Transcendence.MumfordTate.M.FamBaseChange

/-!
# Gauss-Manin assembly

Over ℂ the site facts give the square-lifting property of the Katz connection,
hence freeness and residue bounds. Then descend to any subfield by field extension
compatibility of normal crossings families and flat base change in cohomology.
-/

open CategoryTheory AlgebraicGeometry Polynomial

namespace OAI.NumberTheory.Transcendence.NcfFacts

open LogSch LogFam

attribute [local irreducible] DiffSpace.derived LogFam.space LogFam.Map.space
  LogFam.spaceScalar katz

variable {ι J : Type} [Fintype ι] [SmallCategory J] {m : ι → ℕ}

private lemma basic_of_site [NcfSiteFacts] {R : Type} [CommRing R] [IsNoetherianRing R]
    {F : J ⥤ SchFT R[X]} {V : ∀ j, ι → (F.obj j).X.IdealSheafData} {d : R[X]}
    (h : NcfDiagram (Sp.map C) (polyIdeal d) m F V) (hd : d.Separable) :
    Basic h.log where
  solid := ⟨h.projective, fun j => (NcfSiteFacts.smoothness (h.ncf j) hd).1⟩
  transverse := ⟨NcfSiteFacts.span h.shape.base hd,
    fun j => (NcfSiteFacts.smoothness (h.ncf j) hd).2⟩

/-- Extra output besides Basic when over ℂ. -/
private def Good {d : ℂ[X]} (F : J ⥤ LogFam (polyLine d)) : Prop :=
  letI := drScalar F (spScalars ℂ[X])
  ∀ W i, Katz.LogConnection d (katz F (polyProjection d) (polyForm d) W i)

private lemma good [NcfSiteFacts]
    {F : J ⥤ SchFT ℂ[X]} {V : ∀ j, ι → (F.obj j).X.IdealSheafData} {d : ℂ[X]}
    (h : NcfDiagram (Sp.map C) (polyIdeal d) m F V) (hd : d.Separable) :
    Good h.log := by
  refine (basic_of_site h hd).transverse.logConnection_katz (spScalars ℂ[X]) d
    (hasDeriv_poly_C _ _) (hasDeriv_X d hd) ?_
    (fun z hz s hs j => NcfSiteFacts.twist (h.ncf j) hd z hz s hs)
  intro z hz hz'
  obtain ⟨a,b,e⟩ := hd
  simpa [hz,hz'] using congrArg (eval z) e

section

variable {k : Type} [Field k] [Algebra k ℂ]
variable {d : k[X]} {e : ℂ[X]}

private lemma ff : (mapRingHom (algebraMap k ℂ)).Flat := by
  let := Polynomial.algebra k ℂ
  exact Module.Flat.of_linearEquiv
    (Algebra.IsPushout.equiv k k[X] ℂ ℂ[X]).symm.toLinearEquiv

private lemma descend [CohFacts]
    {F : J ⥤ LogFam (polyLine d)} {G : J ⥤ LogFam (polyLine e)}
    {u : polyLine e ⟶ polyLine d} {f : DMap G F u}
    (hu : u.hom = Sp.map (mapRingHom (algebraMap k ℂ))) (hf : f.IsBC)
    (hd : d.Separable) (he : d.map (algebraMap k ℂ) = e)
    (hF : Basic F) (hG : Basic G) (hg : Good G) :
    Regular F := by
  let := drScalar F (spScalars k[X])
  let := drScalar G (spScalars ℂ[X])
  let s : (polyLine d).X ⟶ Sp k[X] := 𝟙 (Sp k[X])
  let t : (polyLine e).X ⟶ Sp ℂ[X] := 𝟙 (Sp ℂ[X])
  have : IsIso s := inferInstanceAs (IsIso (𝟙 (Sp k[X])))
  have : IsIso t := inferInstanceAs (IsIso (𝟙 (Sp ℂ[X])))
  have bc W i := hF.solid.bc s W t
    (mapRingHom (algebraMap k ℂ)) hf
    ((Category.comp_id _).trans (hu.trans (Category.id_comp _).symm)) (.inl ff) i
  constructor
  · intro W
    refine hF.solid.uniform s W (fun i => ?_)
    have := hF.solid.finite s W i
    exact (hg W i).free_bc (bc W i)
  · intro W i I _ _ b
    exact (hg W i).residue_bc (bc W i) b (f.katz_hcell (polySquare _ hu)
      (polyForm_map _ hu hd he) hF.transverse hG.transverse) he.symm

private lemma regular_of_site [NcfSiteFacts] [CohFacts]
    {F : J ⥤ SchFT k[X]} {V : ∀ j, ι → (F.obj j).X.IdealSheafData}
    (h : NcfDiagram (Sp.map C) (polyIdeal d) m F V) (hd : d.Separable) :
    Regular h.log := by
  let σ := algebraMap k ℂ
  let e := d.map σ
  have he : e.Separable := hd.map
  have D : (polyIdeal d).comap (Sp.map (mapRingHom σ)) = polyIdeal e := by
    rw [polyIdeal,Sp.comap_ideal,Ideal.map_span,Set.image_singleton]
    rfl
  let a := SFT.cartNat F (Sp.map (mapRingHom σ))
  have g := h.baseChange (Sp.isPullback_polynomial σ) a
  rw [D] at g
  exact descend rfl (h.logMatch_isBC g a D fun _ _ => rfl) hd rfl
    (basic_of_site h hd) (basic_of_site g he) (good g he)

end

public theorem assemblyStep [NcfSiteFacts] [LogFam.CohFacts] : NcfFacts where
  basic h hd := basic_of_site h hd
  regular h hd := regular_of_site h hd

end OAI.NumberTheory.Transcendence.NcfFacts
