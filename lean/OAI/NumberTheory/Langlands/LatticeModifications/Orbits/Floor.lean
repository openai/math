module
import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Port
import OAI.NumberTheory.Langlands.LatticeModifications.ComposeLaws
import OAI.NumberTheory.Langlands.PerfectionPullback
public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Setup
import OAI.NumberTheory.Langlands.LatticeModifications.BranchPerfect
import OAI.NumberTheory.Langlands.AG.LC
import OAI.NumberTheory.Langlands.AG.T0
import OAI.NumberTheory.Langlands.AG.Spectral

public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Stage
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetLevels
import OAI.NumberTheory.Langlands.AG.SpaceScheme
import OAI.NumberTheory.Langlands.AG.Trdeg
import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Lifts
import OAI.NumberTheory.Langlands.AG.GrScene

/-! # Ambient dimension and change of level: the clutch as torsor -/

noncomputable section

open OAI.NumberTheory.Langlands
open _root_.CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits
open Port
open Langlands.AG Space Langlands.Witt uAtlas Gauge

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
    {n : ℕ} {E : Type} [Fintype E] {σ : Equiv.Perm E}
    {w : List (Step n E)} {l u : ℕ∞}
    {A B : CommAlgCat.{0} k}
open isoJet

variable (hl : 0 < l)
variable {U : Space k}

private abbrev bundle (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ) (E : Type) (l : ℕ∞) (U : Space k) :=
  pb (toPt (jetPerf p k n E l)) (toPt U)

private def conduit (f : U ⟶ std p k σ w l) :
    bundle p n E l U ⟶ std p k σ w l where
  app x := reset hl (f.app x.val.2) x.val.1
  naturality φ x := (by
    rw [reset_map, ← Hom.naturality]
    rfl)

private lemma conduit_sq (f : U ⟶ std p k σ w l) :
    IsPullback (conduit hl f) (pb.snd ..) (trail ..) (f ≫ trail ..) := by
  refine isPullback_of_app rfl ?_ ?_
  · rintro A ⟨⟨g,x⟩,_⟩ ⟨⟨g',x'⟩,_⟩ h e
    change x = x' at e
    subst x'
    exact Subtype.ext (Prod.ext (reset_inj hl (f.app x) h) rfl)
  · intro A y x e
    obtain ⟨g,hg⟩ := reset_surj hl (x := f.app x) e.symm
    exact ⟨⟨(g,x),rfl⟩,hg,rfl⟩

public lemma atlas_height [Grass.API] (l : ℕ) (pos : 0 < l) :
    StageHeight (std p k σ w l) ((w.map Step.dim).sum + jetDim n E l) := by
  let hl : 0 < (l : ℕ∞) := by exact_mod_cast pos
  obtain ⟨pf,h⟩ := paths_height p k w
  have := h.scene
  have aux (x : (paths p k w).Pt) :
      ∃ (U : Space k) (f : U ⟶ std p k σ w l), OpenImm (f ≫ trail ..) ∧
        x ∈ Set.range (ptMap (f ≫ trail ..)) := by
    obtain ⟨A,y,hy,q,rfl⟩ := IsScheme.exists_chart x
    obtain ⟨s,hs,z,hz⟩ := (trail_zar p k σ w l y q).exists_away
    obtain ⟨r,hr⟩ := exists_primeMap_toAway hs
    refine ⟨_,ofPoint z,?_⟩
    change (trail ..).app z = _ at hz
    rw [ofPoint_comp,hz,range_ptMap_ofPoint]
    exact ⟨hy.away s,r,by rw [point_map,hr]⟩
  choose U f o m using aux
  obtain ⟨t,c⟩ := isCompact_univ.elim_finite_subcover
    (fun x => Set.range (ptMap (f x ≫ trail ..))) (fun x => (o x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,m x⟩)
  apply StageHeight.cover (fun i : t => (o i).base (conduit_sq hl (f i)).flip)
  · intro x
    obtain ⟨i,hi,y,e⟩ := Set.mem_iUnion₂.mp (c (Set.mem_univ (ptMap (trail ..) x)))
    obtain ⟨z,r,_⟩ := (conduit_sq hl (f i)).exists_pt x y e.symm
    exact ⟨⟨i,hi⟩,z,r⟩
  · intro i
    obtain ⟨x,_⟩ := m i
    have := (o i).isPerfect p
    exact (actor_riser p k n E l (pb.isPullback ..) (h.of_open (o i) ⟨x⟩)).2
  · obtain ⟨i,hi,_⟩ := Set.mem_iUnion₂.mp (c (Set.mem_univ h.alive.some))
    exact ⟨⟨i,hi⟩⟩

private def propel (x : (std p k σ w l).BasePts) : jetPerf p k n E l ⟶ std p k σ w l where
  app g := reset hl ((baseConst _ x).app g) g
  naturality _ _ := by rw [reset_map,← Hom.naturality]

private lemma propel_ground (x : (std p k σ w l).BasePts) (g) :
    (propel hl x).app g = reset hl x g :=
  congrArg (fun y => reset hl y g) (baseConst_base x g)

private lemma fiber_bij (le : l ≤ u) (hu : 0 < u) (hl : 0 < l)
    (x : (std p k σ w u).BasePts) :
    Set.BijOn (propel hu x).app ((jetPerf.lower le).app ⁻¹' {1})
      ((lowerStd le).app ⁻¹' {(lowerStd le).app x}) := by
  rw [show (propel hu x).app = _ from funext (propel_ground hu x)]
  refine ⟨?_,(reset_inj hu x).injOn,?_⟩
  · intro g hg
    rw [Set.mem_preimage,reset_lower hl le hu,show (jetPerf.lower le).app g = _ from hg,reset_one]
    rfl
  · intro y hy
    obtain ⟨g,rfl⟩ := reset_surj hu (show (trail ..).app x = (trail ..).app y
      from congrArg (trail p k σ w l).app (show (lowerStd le).app y = _ from hy).symm)
    rw [Set.mem_preimage,Set.mem_singleton_iff,reset_lower hl le hu] at hy
    exact ⟨g,reset_inj hl _ (hy.trans (reset_one ..).symm),rfl⟩

variable (p k σ w) [Grass.API]

public theorem dimension_counts [SceneAPI k] : DimensionCounts p k σ w where
  actor t _ := (actor_height p k n E t).dimension
  path := (paths_height p k w).2.dimension
  atlas t ht := by rw [← Nat.cast_add]; exact (atlas_height t ht).dimension
  truncation l u hl le S h := by
    have pos : 0 < (l : ℕ∞) := by exact_mod_cast hl
    have pos' := pos.trans_le le
    have := (actor_height p k n E l).scene
    have := (actor_height p k n E u).scene
    have : Scene (std p k σ w l) := (atlas_height l hl).scene
    have : Scene (std p k σ w u) := (atlas_height u (by exact_mod_cast pos')).scene
    let f : std p k σ w u ⟶ _ := lowerStd le
    let g : jetPerf p k n E u ⟶ _ := jetPerf.lower le
    let T := g.app ⁻¹' ({1} : Set (jetPerf p k n E l).BasePts)
    have qa : (jetDim n E u : WithBot ℕ∞) = (jetDim n E l : WithBot ℕ∞) + kdim T := by
      have surj : Function.Surjective (g.app : (jetPerf p k n E u).BasePts → _) := by
        intro a
        obtain ⟨b,rfl⟩ := jetPerf.trunc_surj pos a
        exact ⟨_,jetPerf.lower_trunc le b⟩
      have q := Gr.Ac.hom_count (show Gr.IsHom g from jetPerf.lower_isHom le) ⊤ .univ
      rwa [Subgroup.coe_top,Set.image_univ,Set.range_eq_univ.mpr surj,kdim_univ,kdim_univ,
        (actor_height ..).dimension,(actor_height ..).dimension,Set.univ_inter] at q
    have surj : Function.Surjective (f.app : (std p k σ w u).BasePts → _) := by
      intro x
      obtain ⟨b,hb⟩ := exists_represents pos x
      obtain ⟨y,e,_⟩ := hb.lift le
      exact ⟨_,e⟩
    let A := ratPt ⁻¹' S
    have c := Scene.of_lc h
    rw [← kdim_trace c, ← kdim_trace (Scene.preimage f c), qa, add_comm _ (kdim T), ← add_assoc]
    congr 1
    change kdim (f.app ⁻¹' A) = kdim A + _
    rw [((KSet.trace c).preimage f).count f (kdim T), Set.image_preimage_eq A surj]
    intro x hx
    change f.app x ∈ ratPt ⁻¹' S at hx
    rw [Set.inter_eq_self_of_subset_right (Set.preimage_mono (Set.singleton_subset_iff.mpr hx))]
    exact ((KSet.one _).preimage g).bij _ (fiber_bij le pos' pos x)

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits
open Port
open Langlands.AG Space Langlands.Witt uAtlas Gauge isoJet

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    {n : ℕ} {E : Type} [Fintype E] (σ : Equiv.Perm E)
    (w : List (Step n E)) (l : ℕ)

private def twist (hl : 0 < (l : ℕ∞)) : Twist p k σ w l where
  turn := reset hl
  map := reset_map hl
  over _ _ := rfl
  id := reset_one hl
  mul x g h := clasp_ext rfl (by
    simp only [clasp_reset,jetPerf.arrow_mul]
    exact assoc_follow ..)
  torsor _ _ e := by
    obtain ⟨g,rfl⟩ := reset_surj hl e
    exact ⟨g,rfl,fun _ h => reset_inj hl _ h⟩
  columns _ _ _ h := by
    rw [Represents] at h ⊢
    simp only [clasp_reset,jetPerf.arrow_trunc,h,map_mul,inGhost_laurent]
    exact follow_pt_eq ..

private lemma columns (hl : 0 < l) (A : CommAlgCat.{0} k) [PerfectRing A p] :
    Columns p k σ w l A where
  lifts := exists_represents (by exact_mod_cast hl)
  endpoint _ _ h := h.tgt
  moduli y b e := by
    refine ⟨sew σ y (isoJet.pt l (Lats.std p n E A) (inGhost b)) ?_ ?_, ⟨rfl,rfl⟩,
      fun _ ⟨r,h⟩ => clasp_ext r h⟩
    · rw [src_pt,Lats.pt_std]
    · rw [tgt_pt,e]
  ambiguity _ _ _ h := h.iff hl _
  bound _ _ h := h.bounded
  lower _ le _ _ h := h.lower le

private lemma environment (X : Space k) (s : Scene X) (pf : IsPerfect p X) :
    Environment p k X := by
  have := pt_quasiSober X
  exact ⟨inferInstance,pf,s,dim_eq_topological,
    fun _ h => (s.expansion.topologicalKrullDim_eq h).symm⟩

public theorem prepare [Grass.API] [SceneAPI k] : Preparation p k σ w where
  toDimensionCounts := dimension_counts p k σ w
  chains := by
    obtain ⟨pf,h⟩ := paths_height p k w
    exact environment p k _ h.scene pf
  frames l hl := by
    have : IsPerfect p (pt k) := ⟨fun _ => ⟨fun _ _ _ => rfl,fun _ => ⟨(),rfl⟩⟩⟩
    exact {
      actor := environment p k _ (actor_height ..).scene inferInstance
      atlas := environment p k _ (atlas_height l hl).scene ((pb.isPullback ..).isPerfect p)
      surj := trail_zar ..
      torsor := ⟨twist p k σ w l (by exact_mod_cast hl)⟩
      columns := columns p k σ w l hl }

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits
