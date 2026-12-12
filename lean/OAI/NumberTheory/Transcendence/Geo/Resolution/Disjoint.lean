module

public import OAI.NumberTheory.Transcendence.Geo.Blowup.Projective
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleClopen
import OAI.NumberTheory.Transcendence.Geo.Ideal.Map

/-!
# Lines, sections, ample unit loci and ideal sheaves on disjoint unions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution


open AlgebraicGeometry CategoryTheory Limits Scheme LineBundle
open IdealSheafData Filter Topology

variable {ι : Type} {X : ι → Scheme.{0}}

lemma sigma_cover (y : (∐ X :)) : ∃ i, y ∈ Set.range (Sigma.ι X i) :=
  (sigmaOpenCover X).exists_eq y

lemma sigma_open (i : ι) : IsOpenImmersion (Sigma.ι X i) :=
  (sigmaOpenCover X).map_prop i

attribute [local instance] sigma_open

lemma sigma_closed (i : ι) : IsClosedImmersion (Sigma.ι X i) := by
  apply IsClosedImmersion.of_isPreimmersion
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨j,x,rfl⟩ := sigma_cover y
  refine ⟨_, ?_, (Sigma.ι X j).isOpenEmbedding.isOpen_range, Set.mem_range_self x⟩
  rintro _ ⟨x',rfl⟩ ⟨z,e⟩
  cases (sigmaι_eq_iff ..).mp e
  exact hy (Set.mem_range_self _)

attribute [local instance] sigma_closed

lemma sigma_raw (s : ∀ i, (X i).Raw) :
    ∃ t : (∐ X).Raw, ∀ i, (Sigma.ι X i).rawMap t = s i := by
  have h (y : (∐ X :)) : ∃ a, ∀ i x e, (Sigma.ι X i).mapOs' x y e a = s i x := by
    obtain ⟨i,x,rfl⟩ := sigma_cover y
    obtain ⟨a,ha⟩ := ((Sigma.ι X i).bijective_mapOs x).surjective (s i x)
    refine ⟨a,fun j z e => ?_⟩
    cases (sigmaι_eq_iff ..).mp e
    exact ha
  choose t ht using h
  exact ⟨t, fun i => funext fun x => ht _ _ _ rfl⟩

lemma sigma_raw_unit (s : ∀ i, (X i).Rawˣ) :
    ∃ t : (∐ X).Rawˣ, ∀ i, (Sigma.ι X i).rawMap t = (s i).val := by
  obtain ⟨t,ht⟩ := sigma_raw fun i => (s i).val
  have u : IsUnit t := by
    refine Pi.isUnit_iff.mpr fun y => ?_
    obtain ⟨i,x,rfl⟩ := sigma_cover y
    apply (isUnit_map_iff ((Sigma.ι X i).mapOs x) _).mp
    change IsUnit ((Sigma.ι X i).rawMap t x)
    rw [ht]
    exact Pi.isUnit_iff.mp (s i).isUnit x
  exact ⟨u.unit,ht⟩

lemma sigma_line (M : ∀ i, (X i).Line) :
    ∃ L : (∐ X).Line, ∀ i, (Sigma.ι X i).lineMap L = M i := by
  classical
  let P (y : (∐ X :)) (u : (∐ X).Rawˣ) :=
    ∃ i x, Sigma.ι X i x = y ∧ (M i).RegAt x ((Sigma.ι X i).rawMap u)
  have pull {i} {x} {u} (h : P (Sigma.ι X i x) u) :
      (M i).RegAt x ((Sigma.ι X i).rawMap u) := by
    obtain ⟨j,z,e,hz⟩ := h
    cases (sigmaι_eq_iff ..).mp e
    exact hz
  let a : Atlas (∐ X).𝒪 := {
    Frame := P
    cover := by
      intro y
      obtain ⟨i,x,rfl⟩ := sigma_cover y
      obtain ⟨v,hv⟩ := (M i).exists_frame' x
      obtain ⟨u,hu⟩ := sigma_raw_unit (X := X) (Function.update 1 i v)
      exact ⟨u,i,x,rfl, by rwa [hu, Function.update_self]⟩
    eventually := by
      rintro y u ⟨i,x,rfl,h⟩
      exact ((Sigma.ι X i).isOpenEmbedding.isOpenMap.nhds_le x)
        (eventually_map.mpr (h.eventually.mono fun z hz => ⟨i,z,rfl,hz⟩))
    compat := by
      rintro y u v ⟨i,x,rfl,h⟩ hv
      apply Scheme.RegAt.line
      apply ((Sigma.ι X i).regAt_rawMap_iff x _).mp
      let w := Units.map (Sigma.ι X i).rawMap.toMonoidHom u
      rw [map_mul]
      exact (RegAt.frame_iff' (u := w) h).mp (pull hv) }
  refine ⟨a.line,fun i => ext_frame fun x => ?_⟩
  obtain ⟨u,h⟩ := a.cover (Sigma.ι X i x)
  exact ⟨Units.map (Sigma.ι X i).rawMap.toMonoidHom u,
    (a.regAt_line h).pull (Sigma.ι X i) x, pull h⟩

lemma sigma_ample [Finite ι] {V : Set (∐ X :)}
    (h : ∀ i, AmpleUnit ((Sigma.ι X i) ⁻¹' V)) :
    AmpleUnit V := by
  choose M s hM hs hV using h
  obtain ⟨L,hL⟩ := sigma_line M
  obtain ⟨t,ht⟩ := sigma_raw s
  refine ⟨L,t,?_,?_,?_⟩
  · exact (isAmple_iff_clopen_cover _ sigma_cover).mpr fun i => by rw [hL]; exact hM i
  · intro y
    obtain ⟨i,x,rfl⟩ := sigma_cover y
    apply (regAt_pull_iff (Sigma.ι X i) x).mp
    rw [hL, ht]
    exact hs i x
  · intro y
    obtain ⟨i,x,rfl⟩ := sigma_cover y
    rw [← isUnit_map_iff ((Sigma.ι X i).mapOs x)]
    change IsUnit ((Sigma.ι X i).rawMap t x) ↔ _
    rw [ht]
    exact hV i x

lemma sigma_ideal [Finite ι] (I : ∀ i, (X i).IdealSheafData) :
    ∃ J : (∐ X).IdealSheafData, ∀ i, J.comap (Sigma.ι X i) = I i := by
  let := Fintype.ofFinite ι
  refine ⟨∏ j, (I j).map (Sigma.ι X j), fun i => ?_⟩
  rw [IdealSheafData.comap_prod, Finset.prod_eq_single_of_mem i (Finset.mem_univ i), IdealSheafData.comap_map]
  intro j _ ne
  rw [one_eq_top, ← support_eq_bot_iff, support_comap, support_map]
  apply bot_unique
  intro x hx
  obtain ⟨y,e⟩ := closure_minimal (Set.image_subset_range ..)
    (Sigma.ι X j).isClosedMap.isClosed_range
    (show Sigma.ι X i x ∈ closure ((Sigma.ι X j) '' ((I j).support : Set (X j))) from hx)
  cases (sigmaι_eq_iff ..).mp e
  exact (ne rfl).elim

end OAI.NumberTheory.Transcendence.Resolution
