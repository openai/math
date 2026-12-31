module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Field
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair.Gauge
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action.Model
public import OAI.NumberTheory.Langlands.AG.GD.Discrete

import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action.Display
import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Stamp
import OAI.NumberTheory.Langlands.AG.ProperMono
import OAI.NumberTheory.Langlands.AG.Space.PointValues
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # Specialization of signature via the graph model -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action
open AG Space _root_.CategoryTheory

variable {p : ℕ} [Fact p.Prime] {n b D : ℕ}
    {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {X : Space k} {G : GD X} {s : GhostSystem p G n}
    {F : Action s D} {L : s.Lat} {σ : Sig b n}
    {A B : CommAlgCat.{0} k}

namespace Model
variable (m : F.Model L σ)

private def z : (F.pull (G.fromDiscrete m.f)).Display (L.pull (G.fromDiscrete m.f)) σ where
  graph y := m.graph y
  map := m.map
  act a i j := by
    change Lat.gauge (s.mat (G.id.app _)) _ = _
    rw [s.mat_id,Lat.gauge_one]
    rfl

variable (h : ∀ {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
    (x : X (CommAlgCat.of k K)), (F.pair L x).HasSig σ)
include h

private lemma full [PerfectRing A p] (y : m.Y A) : (m.graph y).Full := by
  have := m.per
  have : PerfectLocal p (GD.discrete m.Y).arr := m.per
  intro i j
  let z := m.z
  apply (Comparator.surj_iff (z.C_step i j) (z.U_step i j)
    (z.enter ..) (z.C_le ..) y).mp
  apply ((z.U_step i j).hasRank.isBundle.isFinite.surj_iff _ _).mpr
  intro t
  generalize point y t = a
  obtain ⟨_,_,_,_,_,w,rfl⟩ := pointPerfect p a
  rw [QC.surjLocus_field, Comparator.surj_iff (z.C_step i j) (z.U_step i j)]
  obtain ⟨g,hg⟩ := h (m.f.app w)
  obtain rfl := hg.eq (m.graph w)
  exact hg i j

lemma exact_graph [PerfectLocal p X] [PerfectRing A p] (x : X A) (m : F.Model L σ) :
    (F.pair L x).HasSig σ ∧ Subsingleton ((F.pair L x).Graph σ) := by
  have := m.per
  have bij : Function.Bijective (m.f.app (A:=A)) := by
    apply (Space.isIso_iff_bijective m.f).mp
    apply PerfectLocal.isIso_of_bijective p m.rep m.uc
    intro K _ _ _ _
    constructor
    · intro y z e
      refine m.uniq e (fun i j => ?_)
      suffices ∀ (x : X (CommAlgCat.of k K)), m.f.app y = x →
          ∀ g : (F.pair L x).Graph σ, (m.graph y).C i j = g.C i j from this _ e _
      rintro _ rfl g
      rw [(m.full h y).eq g]
    · intro x
      obtain ⟨y,rfl,-⟩ := m.lift x (h x).choose
      exact ⟨y,rfl⟩
  constructor
  · obtain ⟨y,rfl⟩ := bij.surjective x
    exact ⟨_, m.full h y⟩
  constructor
  intro g g'
  obtain ⟨y,rfl,e⟩ := m.lift x g
  obtain ⟨y',ey,e'⟩ := m.lift _ g'
  obtain rfl := bij.injective ey
  refine Pair.Graph.ext ?_ (funext fun i => funext fun j => (e i j).symm.trans (e' i j))
  funext i
  rw [← g.C_zero, ← g'.C_zero,← e, ← e']

end Model

lemma closed_lower (h : F.Margin L b) (model : ∀ σ : Sig b n, Nonempty (F.Model L σ))
    (S : Set (Sig b n)) (hl : IsLowerSet S) :
    ∃ T : Set X.Pt, IsClosed T ∧
      ∀ {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
      (x : X (CommAlgCat.of k K)), (∃ σ ∈ S, (F.pair L x).HasSig σ) ↔ point x ⊥ ∈ T := by
  let m σ := (model σ).some
  refine ⟨⋃ σ : S, Set.range (ptMap (m σ).f),
    isClosed_iUnion_of_finite (fun σ => (m σ).uc.isClosed_range),?_⟩
  intro K _ _ _ _ x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨σ,hs,g,-⟩
    obtain ⟨y,rfl,-⟩ := (m σ).lift x g
    exact ⟨⟨_,hs⟩,point y ⊥,rfl⟩
  rintro ⟨⟨τ,ht⟩,z,e⟩
  change ptMap (m τ).f z = _ at e
  obtain ⟨_,_,_,_,_,y,rfl⟩ := pointPerfect p z
  rw [ptMap_point, point_eq_iff] at e
  obtain ⟨C,φ,ψ,t,-,-,e⟩ := e
  obtain ⟨_,_,_,_,_,ρ,-⟩ := residuePerfect p t
  refine ⟨_,hl ?_ ht,(h.point x).actualHasSig⟩
  have hs := (h.point x).actualHasSig.mapped (ψ ≫ ρ).hom.toRingHom
  rw [F.pair_map L (ψ ≫ ρ) x,X.map_comp,← e,← X.map_comp,← (m τ).f.naturality] at hs
  exact hs.choose_spec.order ((m τ).graph ((m τ).Y.map (φ ≫ ρ) y))


namespace Constant

variable (x : Pair p D n k)

def base (k : Type) [CommRing k] := Spec (CommAlgCat.of k k)

instance : PerfectLocal p (base k) :=
  have : PerfectRing (CommAlgCat.of k k) p := inferInstanceAs (PerfectRing k p)
  inferInstanceAs (PerfectLocal p (Spec _))

def act : Action (GhostSystem.trivial p (GD.discrete (base k)) n) D where
  T {A} _ (φ : CommAlgCat.of k k ⟶ A) := (x.map φ.hom.toRingHom).T
  map {A _} _ _ ψ (φ : CommAlgCat.of k k ⟶ A) := congrArg Pair.T
    (Pair.map_comp ψ.hom.toRingHom φ.hom.toRingHom x).symm
  act _ := by
    change 1 * _ = _ * MatUnit.map _ 1
    rw [one_mul,map_one,mul_one]; rfl


def lattice : (GhostSystem.trivial p (GD.discrete (base k)) n).Lat where
  atPt {A} _ (φ : CommAlgCat.of k k ⟶ A) := (x.map φ.hom.toRingHom).M
  map {A _} _ _ ψ (φ : CommAlgCat.of k k ⟶ A) := congrArg Pair.M
    (Pair.map_comp ψ.hom.toRingHom φ.hom.toRingHom x).symm
  act _ := Lat.gauge_one _

variable {x}

lemma margin (h : x.Margin b) : (act x).Margin (lattice x) b :=
  ⟨h.pos,fun {A} _ (φ : CommAlgCat.of k k ⟶ A) => h.map φ.hom.toRingHom⟩

variable (model : ModelAPI p k) (h : x.Margin b)
include model h

lemma exact_of_field (hs : ∀ {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p]
    (φ : k →+* K), (x.map φ).HasSig σ) :
    x.HasSig σ ∧ Subsingleton (x.Graph σ) := by
  have : PerfectRing (CommAlgCat.of k k) p := inferInstanceAs (PerfectRing k p)
  rw [← x.map_id]
  exact Model.exact_graph (F := act x) (L := lattice x) (σ := σ) (A := CommAlgCat.of k k)
    (fun {K} _ _ _ _ (φ : CommAlgCat.of k k ⟶ CommAlgCat.of k K) => hs φ.hom.toRingHom)
    (𝟙 (CommAlgCat.of k k)) (model (margin h) σ).some


lemma closed (S : Set (Sig b n)) (hS : IsLowerSet S) :
    ∃ I : Ideal k, ∀ {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p] (φ : k →+* K),
      (∃ σ ∈ S, (x.map φ).HasSig σ) ↔ I ≤ RingHom.ker φ := by
  obtain ⟨T,ht,e⟩ := closed_lower (margin h) (model (margin h)) S hS
  let t : base k (CommAlgCat.of k k) := 𝟙 _
  let U := point t ⁻¹' T
  have hu : IsClosed U := ht.preimage (continuous_point t)
  refine ⟨PrimeSpectrum.vanishingIdeal U, ?_⟩
  intro K _ _ _ φ
  let := φ.toAlgebra
  let ψ : CommAlgCat.of k k ⟶ CommAlgCat.of k K :=
    CommAlgCat.ofHom { φ with commutes' := fun _ => rfl }
  change _ ↔ primeMap ψ ⊥ ∈ PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal U : Set _)
  rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hu.closure_eq]
  change _ ↔ point t _ ∈ T
  rw [← point_map,← e]
  rfl


end Constant

lemma stable_and_order [Nontrivial k] {x : Pair p D n k} (hs : x.HasSig σ) :
    σ.Stable ∧ ∀ τ : Sig b n, x.Graph τ → σ ≤ τ := by
  have : Nontrivial (CommAlgCat.of k k) := inferInstanceAs (Nontrivial k)
  obtain ⟨t⟩ := (inferInstance : Nonempty (PrimeSpectrum (CommAlgCat.of k k)))
  obtain ⟨_,_,_,_,_,φ,-⟩ := residuePerfect p t
  obtain ⟨g,hg⟩ := hs.mapped φ.hom.toRingHom
  exact ⟨hg.stable,fun _ z => hg.order (z.map _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action
