module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatGlue.LocalFrame
public import OAI.NumberTheory.Langlands.LatticeModifications.Order

/-! # Perfect affine points of the lattice space -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space LatGlue

variable {k : Type} [CommRing k] {p n : ℕ} [Fact p.Prime] {E : Type}
  {A B C : CommAlgCat.{0} k}

lemma finite_cover {P : A → Prop} (h : ∀ q : PrimeSpectrum A, ∃ s ∉ q.asIdeal, P s) :
    ∃ (ι : Type) (_ : Finite ι) (s : ι → A), Cover s ∧ ∀ i, P (s i) := by
  have hs : Cover (Subtype.val : {s // P s} → A) := by
    intro q
    obtain ⟨s,hq,hp⟩ := h q
    exact ⟨⟨s,hp⟩,hq⟩
  obtain ⟨t,ht,ht'⟩ := (Ideal.span_eq_top_iff_finite _).mp hs.span
  refine ⟨t,inferInstance,Subtype.val,?_,?_⟩
  · intro q
    by_contra! he
    apply q.isPrime.ne_top
    apply top_unique
    rw [← ht', Ideal.span_le]
    exact fun s h ↦ he ⟨s,h⟩
  · rintro ⟨s,h⟩
    obtain ⟨⟨_,hp⟩,rfl⟩ := ht h
    exact hp

variable [ZeroCast k p] [PerfectRing k p] [PerfectRing A p]

namespace Lat

variable {ι : Type} {s : ι → A}

lemma mem_cover (hs : Cover s) (L : Lat p n A) (x : Vec p n A)
    (h : ∀ i, mapVec (toAway (s i)).hom.toRingHom x ∈
      (L.map (toAway (s i)).hom.toRingHom).sub) :
    x ∈ L.sub := by
  suffices h : ∃ y, inc L.sub y = x from by obtain ⟨y,rfl⟩ := h; exact y.property
  apply L.isBC.in_range_dual L.rank.toFiniteProjective
  intro d hd
  apply hs.regular
  intro i
  let f := (toAway (s i)).hom.toRingHom
  let r := Ghost.map (p := p) f
  obtain ⟨d',e,-⟩ := (isBC_latEntry (Fin n) r) (r.toSemilinearMap.comp d)
  have hd' (y) : d' (mapVec f y) = r (d y) := e y
  change ∃ _, _ = r (d x)
  rw [← hd']
  exact span_regular d' _ (by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨a,ha⟩ := hd ⟨y,hy⟩
    change _ = d y at ha
    rw [hd', ← ha, Ghost.map_witt]
    exact ⟨_,rfl⟩) (h i)

lemma le_cover (hs : Cover s) (L M : Lat p n A)
    (h : ∀ i, L.map (toAway (s i)).hom.toRingHom ≤ M.map (toAway (s i)).hom.toRingHom) :
    L ≤ M :=
  fun x hx ↦ mem_cover hs M x fun i ↦ h i (L.baseMap _ ⟨x,hx⟩).property

lemma le_away (L M : Lat p n A)
    (h : ∀ q : PrimeSpectrum A, ∃ s ∉ q.asIdeal,
      L.map (toAway s).hom.toRingHom ≤ M.map (toAway s).hom.toRingHom) :
    L ≤ M := by
  obtain ⟨_,_,_,hs,h⟩ := finite_cover h
  exact le_cover hs L M h

lemma pt_le {L M : Lat p n A} : L.pt ≤ M.pt ↔ L ≤ M := by
  refine ⟨fun h ↦ le_away _ _ fun q ↦ ?_, fun h ↦ shrinkHom_pt.mono h⟩
  let F := onPerfect p k n
  change (lat.eta p k n).app (F.rawEquiv A L) ≤ (lat.eta p k n).app (F.rawEquiv A M) at h
  obtain ⟨s,hs,h⟩ := (lat.local_of_eta_le h q).exists_away
  change F.raw.map _ _ ≤ F.raw.map _ _ at h
  erw [← F.rawEquiv_map, ← F.rawEquiv_map] at h
  refine ⟨s,hs,?_⟩
  change (show Lat p n (AwayAlg s) from F.map (toAway s) L) ≤ F.map (toAway s) M
  rw [← (F.rawEquiv _).symm_apply_apply (F.map (toAway s) L),
    ← (F.rawEquiv _).symm_apply_apply (F.map (toAway s) M)]
  exact map_mono (core.proj p (AwayAlg s)).hom.toRingHom h

lemma pt_injective : Function.Injective (pt : Lat p n A → lat p k n A) :=
  fun _ _ h ↦ le_antisymm (pt_le.mp h.le) (pt_le.mp h.ge)

lemma frame_away (x : lat p k n A) (q : PrimeSpectrum A) :
    ∃ s ∉ q.asIdeal, ∃ g, (lattice g).pt = (lat p k n).map (toAway s) x := by
  have h : Near q (fun {B} f ↦ ∀ [PerfectRing B p], ∃ g,
      (lattice g).pt = (lat p k n).map f x) := by
    obtain ⟨s,hs,u,hu⟩ := (lat.zar_eta.surj x q).exists_away
    obtain ⟨L,rfl⟩ := ((onPerfect p k n).rawEquiv _).surjective u
    change pt (A := AwayAlg s) L = _ at hu
    obtain ⟨r,hr⟩ := exists_primeMap_toAway hs
    apply Near.of_near_away hr
    obtain ⟨t,ht,h⟩ := locally_lattice L r
    refine ⟨t,ht,?_⟩
    intro B f hf _
    obtain ⟨g,e⟩ := h f hf
    exact ⟨g, by rw [← e, pt_map _ L, hu, Space.map_comp]⟩
  obtain ⟨s,hs,h⟩ := h.exists_away
  exact ⟨s,hs,h⟩

lemma pt_surjective : Function.Surjective (pt : Lat p n A → lat p k n A) := by
  intro x
  obtain ⟨ι,_,s,hs,h⟩ := finite_cover (frame_away x)
  choose g hg using h
  have hc : Compatible g := by
    intro B _ f i j hi hj
    have e (i) (hi) :
        pt (lattice (MatUnit.map (Ghost.res (liftAway (s i) f hi)) (g i))) =
          (lat p k n).map f x := by
      rw [← map_lattice, pt_map, hg, ← Space.map_comp, toAway_liftAway]
    have q := congrArg sub (pt_injective ((e j hj).trans (e i hi).symm))
    rw [lattice_sub, lattice_sub] at q
    exact (generated_le _ _).mp q.le
  obtain ⟨L,hL⟩ := LatGlue.glue g hs hc
  exact ⟨L, hs.ext (X := lat p k n) fun i ↦ by rw [← pt_map, hL, hg]⟩

lemma pt_bijective : Function.Bijective (pt : Lat p n A → lat p k n A) :=
  ⟨pt_injective, pt_surjective⟩

end Lat

namespace Lats

lemma pt_bijective : Function.Bijective (pt : Lats p n E A → latSpace p k n E A) := by
  constructor
  · exact fun _ _ h ↦ funext fun i ↦ Lat.pt_injective (congrFun h i)
  · intro x
    choose y hy using fun i ↦ Lat.pt_surjective (x i)
    exact ⟨y,funext hy⟩

lemma pt_le {x y : Lats p n E A} : x.pt ≤ y.pt ↔ x ≤ y :=
  forall_congr' fun _ ↦ Lat.pt_le

end Lats
end OAI.NumberTheory.Langlands.LatticeModifications
