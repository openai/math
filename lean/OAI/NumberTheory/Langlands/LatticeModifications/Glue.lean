module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatGlue.Jets
public import OAI.NumberTheory.Langlands.LatticeModifications.GluePoint
public import OAI.NumberTheory.Langlands.LatticeModifications.LatFr.Jet

/-! # Frames on perfect affines -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space LatGlue

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B C : CommAlgCat.{0} k} {l m : ℕ∞}

section Restrict
omit [PerfectRing k p]
variable [PerfectRing B p] [PerfectRing C p]

abbrev Lat.res (f : A ⟶ B) (L : Lat p n A) := L.map f.hom.toRingHom
abbrev LatFr.res (f : A ⟶ B) (x : LatFr p n l A) := x.map f.hom.toRingHom

lemma Lat.res_comp (f : A ⟶ B) (g : B ⟶ C) (L : Lat p n A) :
    L.res (f ≫ g) = (L.res f).res g := Lat.map_comp g.hom.toRingHom f.hom.toRingHom L

abbrev Lat.jres (L : Lat p n A) (l : ℕ∞) (f : A ⟶ B) :
    L.Jet l →ₛₗ[jmap (p := p) (l := l) f] (L.res f).Jet l :=
  jetMap l _ rfl

lemma Lat.jres_comp (L : Lat p n A) (f : A ⟶ B) (g : B ⟶ C) (t : A ⟶ C)
    (e : f ≫ g = t) (h : (L.res f).res g = L.res t) (x : L.Jet l) :
    Lat.jetMap l _ h (L.jres l f x) = L.jres l t x := by
  subst t
  exact jetMap_comp rfl h rfl x

end Restrict

namespace LatFr
variable [PerfectRing A p] {ι : Type} {s : ι → A}

lemma pt_injective : Function.Injective (pt : LatFr p n l A → oneFrame p k n l A) := by
  intro x y e
  have he := congrArg (oneFrame.proj p k n l).app e
  rw [oneFrame.proj_pt, oneFrame.proj_pt] at he
  have ey := (Lat.pt_injective he).symm
  let F := onPerfect p k n l
  have h (q : PrimeSpectrum A) :
      ∃ s ∉ q.asIdeal, x.res (toAway s) = y.res (toAway s) := by
    change F.raw.toSheafify.app (F.rawEquiv A x) = F.raw.toSheafify.app (F.rawEquiv A y) at e
    obtain ⟨s,hs,h⟩ := (F.raw.zarEquiv_toSheafify.inj e q).exists_away
    erw [← F.rawEquiv_map, ← F.rawEquiv_map] at h
    exact ⟨_,hs,(F.rawEquiv _).injective h⟩
  obtain ⟨_,_,s,hs,h⟩ := finite_cover h
  apply jetEquiv_injective x y rfl ey
  refine LinearEquiv.ext fun v ↦ funext fun a ↦ hs.jet_ext fun i ↦ ?_
  let f := (toAway (s i)).hom.toRingHom
  have e₁ := x.jetEquiv_map rfl f (x.map f) rfl rfl rfl v
  have e₂ := y.jetEquiv_map ey f (x.map f) rfl rfl (h i).symm v
  exact congrFun (e₁.symm.trans e₂) a

lemma lat_eq {x : oneFrame p k n l A} {L : Lat p n A}
    (h : L.pt = (oneFrame.proj p k n l).app x)
    [PerfectRing B p] (f : A ⟶ B) (y : LatFr p n l B)
    (hy : y.pt = (oneFrame p k n l).map f x) :
    y.lat = L.res f := by
  apply Lat.pt_injective
  rw [← oneFrame.proj_pt, hy, Hom.naturality, ← h, Lat.res, Lat.pt_map]

local notation "jm" => jmap (p := p) (l := l)

lemma pt_glue (x : oneFrame p k n l A) (hs : Cover s) (y : ∀ i, LatFr p n l (AwayAlg (s i)))
    (h : ∀ i, (y i).pt = (oneFrame p k n l).map (toAway (s i)) x) :
    ∃ z : LatFr p n l A, z.pt = x := by
  obtain ⟨L,hL⟩ := Lat.pt_surjective ((oneFrame.proj p k n l).app x)
  have hy i := lat_eq hL (toAway (s i)) _ (h i)
  suffices e : ∃ g : L.Jet l ≃ₗ[JetRing p l A] (Fin n → JetRing p l A), ∀ i a,
      (y i).jetEquiv (hy i) (L.jres l (toAway (s i)) a) = jm (toAway (s i)) ∘ g a by
    obtain ⟨g,hg⟩ := e
    refine ⟨ofJetEquiv g, hs.ext fun i ↦ ?_⟩
    rw [← h, ← pt_map]
    apply congrArg pt
    apply map_of_jetEquiv _ (ofJetEquiv_lat g) _ _ (hy i) rfl
    rw [jetEquiv_ofJetEquiv]
    exact hg i
  refine Cover.jet_equiv
    (fun i ↦ L.jres l (toAway (s i))) (fun i ↦ Lat.isBC_jetMap _ _ _)
    (fun i ↦ latEntry (Fin n) (jm (toAway (s i)))) hs
    (L.rank_jet l).toFiniteProjective (FiniteProjective.of_instances ..)
    (fun _ ↦ isBC_latEntry ..) (fun i ↦ (y i).jetEquiv (hy i)) ?_
  intro B _ f i hi
  have e (j hj) : ((y j).res (liftAway (s j) f hj)).pt = (oneFrame p k n l).map f x := by
    rw [res, pt_map, h, ← Space.map_comp, toAway_liftAway]
  let z := (y i).res (liftAway _ f hi)
  have hz := lat_eq hL f z (e i hi)
  refine ⟨_, _, _, _, _, _, z.jetEquiv hz, L.jres l f, latEntry _ (jm f), ?_⟩
  intro j hj
  have hj' : (L.res (toAway (s j))).res (liftAway _ f hj) = L.res f := by
    rw [← Lat.res_comp, toAway_liftAway]
  refine ⟨Lat.jetMap l _ hj', latEntry _ (jm _), Lat.isBC_jetMap _ _ _, isBC_latEntry ..,
    L.jres_comp _ _ f (toAway_liftAway ..) hj', fun a ↦ ?_, ?_⟩
  · exact funext fun k ↦ show jm (liftAway _ f hj) (jm _ (a k)) = jm f (a k)
      from by rw [jmap_comp, toAway_liftAway]
  · exact (y j).jetEquiv_map (hy j) _ z hz hj' (pt_injective ((e j hj).trans (e i hi).symm))

lemma pt_bijective : Function.Bijective (pt : LatFr p n l A → oneFrame p k n l A) := by
  refine ⟨pt_injective, fun x ↦ ?_⟩
  let F := onPerfect p k n l
  have h (q : PrimeSpectrum A) :
      ∃ s ∉ q.asIdeal, ∃ y, pt y = (oneFrame p k n l).map (toAway s) x := by
    obtain ⟨s,hs,y,hy⟩ := (F.raw.zarEquiv_toSheafify.surj x q).exists_away
    obtain ⟨y,rfl⟩ := (F.rawEquiv _).surjective y
    exact ⟨_,hs,y,hy⟩
  obtain ⟨_,_,_,hs,h⟩ := finite_cover h
  choose y hy using h
  exact pt_glue x hs y hy

end LatFr

variable [PerfectRing A p]

lemma Frames.pt_bijective : Function.Bijective
    (Frames.pt : Frames p n E l A → frame p k n E l A) := by
  constructor
  · exact fun _ _ h ↦ funext fun i ↦ LatFr.pt_injective (congrFun h i)
  · intro x
    choose y hy using fun i ↦ LatFr.pt_bijective.surjective (x i)
    exact ⟨y,funext hy⟩

end OAI.NumberTheory.Langlands.LatticeModifications
