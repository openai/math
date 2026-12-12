module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
public import OAI.NumberTheory.Transcendence.Lefschetz.ProbeB
public import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometry
import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightComparison
import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Weight
import OAI.NumberTheory.Transcendence.PeriodRelations.Compactification.LocalComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology.WeightTest


noncomputable section
open AlgebraicGeometry CategoryTheory Opposite Function TopologicalSpace
open scoped unitInterval

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Sway
open Cell Deligne Betti

-- As in Betti.Comparison, but need only metrizability.
lemma metric_middle (X : TopCat.{0}) [MetrizableSpace X] :
    ((toMiddle ℂ).app (op X)).Qiso := by
  have flat : ((Test.all X).sheaf ℂ).Flabby := fun _ => Test.flabby
  exact (flat.qiso_intoRsections (Test.boundedBelow_sheaf _)).comp
    Test.subdivides_all.qiso_toGlobal

attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg
  CxSh.Hom.rg Geom.pushCx Cell.coh Cell.cohNat

section InWeightFiltration

variable {J K : Type*} [Category* J] [Category* K]
  (A : Cell J) {i : ℤ}

abbrev TestFor (F : J ⥤ TopCat.{0}) :=
  FilTest ((topSites.pre F).constants ℂ).Rsections

def InWeightFiltration (F : J ⥤ TopCat.{0}) (t : TestFor F)
    (w : ℤ) (x : A.HS F ℂ i) : Prop :=
  ∃ y, Zig x y ∧ y ∈ t.onCoh A i w

lemma filtration_map_iff (L : J ⥤ K) (F : K ⥤ TopCat.{0}) (t : TestFor F)
    (w : ℤ) (x : (A.map L).HS F ℂ i) :
    InWeightFiltration (A.map L) F t w x ↔
    InWeightFiltration A (L ⋙ F) (t.pre L.op) w (A.mapS L F ℂ i x) := by
  let e := A.cohMapIso L (((topSites.pre F).constants ℂ).Rsections)
  unfold InWeightFiltration
  symm
  refine (Cx.iso_qiso e i).2.exists.trans (exists_congr fun y => and_congr ?_ ?_)
  · exact (zig_map_iff L F x y).symm
  · exact t.map_mem_iff L A y

def CompatibleWeightTests (F : J ⥤ TopCat.{0}) (t u : TestFor F) :=
  ∀ (A : Cell J) (i w : ℤ) (x : A.HS F ℂ i), InWeightFiltration A F t w x ↔ InWeightFiltration A F u w x

lemma synced_of {F : J ⥤ TopCat.{0}} {t u : TestFor F}
    (h : ∀ (A : Cell J) (i w : ℤ) x, x ∈ t.onCoh A i w ↔ x ∈ u.onCoh A i w) :
    CompatibleWeightTests F t u :=
  fun A i w _ => exists_congr fun y => and_congr Iff.rfl (h A i w y)

lemma CompatibleWeightTests.pre {F : K ⥤ TopCat.{0}} {t u : TestFor F}
    (h : CompatibleWeightTests F t u) (L : J ⥤ K) :
    CompatibleWeightTests (L ⋙ F) (t.pre L.op) (u.pre L.op) := by
  intro A i w x
  obtain ⟨y,rfl⟩ := (A.mapS L F ℂ i).surjective x
  rw [← filtration_map_iff, ← filtration_map_iff]
  exact h ..

variable {F G : J ⥤ Twin}

abbrev inside (F : J ⥤ Twin) := F ⋙ Arrow.leftFunc
abbrev inDiagramFiltration (F : J ⥤ Twin) (w : ℤ) (x : A.HS (inside F) ℂ i) :=
  InWeightFiltration A (inside F) (test.pre F.op) w x

abbrev nose (u : F ⟶ G) : inside F ⟶ inside G :=
  Functor.whiskerRight u Arrow.leftFunc

attribute [local irreducible] Test.toMiddle in
lemma bij_zig (F : J ⥤ TopCat.{0}) (h : ∀ j, MetrizableSpace (F.obj j)) :
    Bijective (A.zig F ℂ i) := by
  apply A.qiso_cohNat (f := (toMiddle ℂ).whisker F.op) _ i
  intro a
  have := h (A.X a)
  exact metric_middle (F.obj (A.X a))

lemma face_change (u : F ⟶ G) (hu : ∀ j, Turns (u.app j))
    (mf : ∀ j, MetrizableSpace ((inside F).obj j))
    (mg : ∀ j, MetrizableSpace ((inside G).obj j))
    (h : Injective (A.natS ℂ i (nose u)))
    (x : A.HS (inside G) ℂ i) (w : ℤ) :
    inDiagramFiltration A F w (A.natS ℂ i (nose u) x) ↔ inDiagramFiltration A G w x := by
  let f := (changePair A u constants.Rsections).H i
  have map {x : A.HS (inside G) ℂ i} {y} (hz : Zig x y) :
      Zig (A.natS ℂ i (nose u) x) (f y) := hz.nat _
  constructor
  · rintro ⟨z, hz, hw⟩
    obtain ⟨y,rfl⟩ := (qiso_change A u hu i).2 z
    refine ⟨y, ?_, (mem_change A u hu i w y).mp hw⟩
    obtain ⟨x', hx'⟩ := (bij_zig A (i := i) _ mg).2 (A.zag _ ℂ i y)
    have e : x = x' := h ((bij_zig A _ mf).1 (Eq.trans hz (map hx').symm))
    exact e ▸ hx'
  · rintro ⟨y,hz,hw⟩
    exact ⟨_, map hz, (mem_change A u hu i w y).mpr hw⟩
end InWeightFiltration

section Diagram

open SnPair

attribute [local implicit_reducible] Arrow.leftFunc
  openF

abbrev door (S : Scheme.{0}) : SnPair S ⥤ Arrow (SFT S) where
  obj X := Arrow.mk X.j
  map f := Arrow.homMk f.U f.bar f.comm
  map_id _ := rfl
  map_comp _ _ := rfl

variable {S : Scheme.{0}} (D : Cell (SnPair S))

abbrev cap (F : SFT S ⥤ TopCat.{0}) : SnPair S ⥤ Twin :=
  door S ⋙ F.mapArrow

abbrev act {F G : SFT S ⥤ TopCat.{0}} (u : F ⟶ G) :
    cap F ⟶ cap G :=
  Functor.whiskerLeft (door S) ((Functor.mapArrowFunctor _ _).map u)

public abbrev bare := D.map (openF S)

variable {i : ℤ}

abbrev Passes (F : SFT S ⥤ TopCat.{0}) (w : ℤ) (x : (bare D).HS F ℂ i) :=
  inDiagramFiltration D (cap F) w (D.mapS (openF S) F ℂ i x)

open Functor in
lemma passes_nat {F G : SFT S ⥤ TopCat.{0}} (u : F ⟶ G)
    (hu : ∀ j, Turns ((act u).app j))
    (mf : ∀ j, MetrizableSpace (F.obj j))
    (mg : ∀ j, MetrizableSpace (G.obj j))
    (h : Injective (D.natS ℂ i (whiskerLeft (openF S) u)))
    (x : (bare D).HS G ℂ i) (w : ℤ) :
    Passes D F w ((bare D).natS ℂ i u x) ↔ Passes D G w x := by
  rw [Passes, mapS_natS]
  exact face_change D (act u) hu (fun _ => mf _) (fun _ => mg _) h _ _

open OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin

lemma passes_probe [StiffGeometry] [AnRegular]
    (p : C(I,S.pt ℂ)) (t : I) {s : S.pt ℂ} (e : p t = s)
    (metric : ∀ X, MetrizableSpace ((SFT.anProbe p).obj X))
    (x : (bare D).probeB p ℂ i) (w : ℤ) :
    Passes D (SFT.anFunctor s) w ((bare D).evB ℂ i p t e x) ↔
      Passes D (SFT.anProbe p) w x := by
  refine passes_nat D (Functor.whiskerLeft (SFT.anOver S) (SpaceOver.ev p t e))
    (fun X => ?_) (fun j => (j.bettiRegular _).metrizable) metric ?_ x w
  · have h := Pair.pairing X
    exact turns_ev p t e (.interval t) _ h.embedding h.proper h.sep h.move
  · have r : D.Stiff (openF S ⋙ SFT.anOver S) p :=
      stiff_of_rigid fun j => (Pair.pairing (D.X j)).rigid p
    exact (r.bijective ℂ i (.id I) t (.interval t) e).1

lemma passes_anBC [AnRegular] {T : Scheme.{0}} (u : T ⟶ S)
    {t : T.pt ℂ} {s : S.pt ℂ} (e : u.pt t = s)
    (x : (bare D).HB s ℂ i) (w : ℤ) :
    Passes D (SFT.baseChangeFunctor u ⋙ SFT.anFunctor t) w
        ((bare D).natS ℂ i (SFT.anBC u e) x) ↔
      Passes D (SFT.anFunctor s) w x := by
  refine passes_nat D (SFT.anBC u e) (fun Y => ?_)
    (fun j => ((j.baseChange u).bettiRegular _).metrizable)
    (fun j => (j.bettiRegular _).metrizable)
    ((D.natS_bijective_of_isIso ..).1) x w
  exact turns_homeo _ ((Y.U.cart u).isHomeomorph_an e)
    ((Y.bar.cart u).isHomeomorph_an e)

end Diagram

section Fiber
open Geo SnPair

attribute [local implicit_reducible]
  openF SFT.baseChangeFunctor SnPair.baseChangeFunctor

variable {k : Type} [Field k] (a : k →+* ℂ)

abbrev points := SFT.anFunctor (Sp.pt a)

lemma field_test :
    test.pre (cap (points a)).op = basisWeight a ℂ :=
  OAI.NumberTheory.Transcendence.PeriodRelations.Compactification.pre_weightTest (cap (points a))
    (topSites.preMap Arrow.leftToRight) constants

variable [Mixed]

lemma synced :
    CompatibleWeightTests (openF _ ⋙ points a) ((weightTest a ℂ).pre (openF _).op)
      (test.pre (cap (points a)).op) := by
  rw [field_test]
  exact synced_of (basisWeight_agrees a)

variable {S : Scheme.{0}} (u : Sp k ⟶ S)

attribute [local irreducible] Sites.Map.weightTest FilTest.extended

lemma synced_base :
    CompatibleWeightTests (openF _ ⋙ SFT.baseChangeFunctor u ⋙ points a)
      (((weightTest a ℂ).pre (SFT.baseChangeFunctor u).op).pre (openF _).op)
      (test.pre (cap (SFT.baseChangeFunctor u ⋙ points a)).op) :=
  (synced a).pre (SnPair.baseChangeFunctor u)

variable {i : ℤ}

lemma mem_W_filtration (X : Cell (SchFT k)) (w : ℤ) (x : X.HB (Sp.pt a) ℂ i) :
    x ∈ X.W a ℂ i w ↔ InWeightFiltration X (points a) (weightTest a ℂ) w x := by
  constructor
  · intro hx
    have hz := (ZigComparison.zigs X (Sp.pt a) ℂ i).zig_betSh x
    exact ⟨_, hz, (mem_W_iff_of_zig hz).mp hx⟩
  · rintro ⟨_,hz,hw⟩
    exact (mem_W_iff_of_zig hz).mpr hw

variable (D : Cell (SnPair S))

lemma mem_W_bch (w : ℤ) (x : ((bare D).bch u).HB (Sp.pt a) ℂ i) :
    x ∈ ((bare D).bch u).W a ℂ i w ↔
      Passes D (SFT.baseChangeFunctor u ⋙ points a) w
        ((bare D).mapS (SFT.baseChangeFunctor u) (points a) ℂ i x) := by
  exact (mem_W_filtration a _ w x).trans
    ((filtration_map_iff (bare D) (SFT.baseChangeFunctor u) _ _ w x).trans
      ((filtration_map_iff D (openF S) _ _ w _).trans (synced_base a u D i w _)))

lemma pullW_iff [AnRegular]
    {s : S.pt ℂ} (e : u.pt (Sp.pt a) = s) (x : (bare D).HB s ℂ i) (w : ℤ) :
    ((bare D).bc u).pullB ℂ i e x ∈ ((bare D).bch u).W a ℂ i w ↔
      Passes D (SFT.anFunctor s) w x := by
  rw [mem_W_bch, Along.pullB_bc, LinearEquiv.apply_symm_apply]
  exact passes_anBC ..

end Fiber

section Path

open Geo SnPair

variable [AnRegular] {B : Scheme.{0}}
  (S : SFT B) (p : C(I, S.X.pt ℂ))
  {b : B.pt ℂ} (hp : ∀ t, S.π.pt (p t) = b)
include hp

-- As for Circle. Here the path need not be an embedding.
lemma metric_probe (X : SFT S.X) : MetrizableSpace ((SFT.anProbe p).obj X) := by
  let X' : SFT B := ⟨_, X.π ≫ S.π⟩
  let Y := (SFT.anOver _).obj X
  have : MetrizableSpace ((SpaceOver.onSet {z | S.π.pt z = b}).obj Y) :=
    (X'.bettiRegular b).metrizable
  exact (Y.topCart_probeOnSet (u := {z | S.π.pt z = b}) p hp).isEmbedding.metrizableSpace

/-- For a probe class, whether its evaluation has weight ≤ w
is independent of time and of the field fiber used. -/
public theorem steady [StiffGeometry] [Mixed]
    (D : Cell (SnPair S.X)) {i : ℤ} (z : (bare D).probeB p ℂ i) (w : ℤ) :
    ∃ q : Prop, ∀ (t : I) {s : S.X.pt ℂ} (es : p t = s)
      {k : Type} [Field k] (a : k →+* ℂ) (u : Sp k ⟶ S.X) (e : u.pt (Sp.pt a) = s),
      ((bare D).bc u).pullB ℂ i e ((bare D).evB ℂ i p t es z) ∈
        ((bare D).bch u).W a ℂ i w ↔ q :=
  ⟨_, fun t _ es _ _ a u e =>
    (pullW_iff a u D e _ w).trans (passes_probe D p t es (metric_probe S p hp) z w)⟩

end Path
end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Sway
