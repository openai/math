module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.FlagAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action
public import OAI.NumberTheory.Langlands.AG.GD.Stable

public import OAI.NumberTheory.Langlands.AG.Space.PointValues
import OAI.NumberTheory.Langlands.AG.PointEq

/-! # Signature stratification -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse
open AG Space CategoryTheory

variable (p : ℕ) [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  {X Y : Space k} {G : GD X} {H : GD Y} {A : CommAlgCat.{0} k}

namespace Action.Margin
variable {p} {n D b : ℕ} {s : GhostSystem p G n} {F : Action s D} {L : s.Lat}
  {σ : Sig b n} [FlagAPI]
  (h : F.Margin L b)

include h

lemma partition (t : X.Pt) : ∃! σ : Sig b n, t ∈ F.locus L σ := by
  obtain ⟨K,_,_,_,_,x,rfl⟩ := pointPerfect p t
  obtain ⟨σ, hs⟩ := FlagAPI.exists_sig (h.point x)
  refine ⟨σ,⟨K,inferInstance,inferInstance,inferInstance,inferInstance,x,hs,rfl⟩,?_⟩
  rintro τ ⟨K',_,_,_,_,y,ht,e⟩
  obtain ⟨B,φ,ψ,t,-,-,e'⟩ := (point_eq_iff ..).mp e
  obtain ⟨_,_,_,_,_,ρ,-⟩ := residuePerfect p t
  have hs' := flags.map (h.point x) hs (ψ ≫ ρ).hom.toRingHom
  have ht' := flags.map (h.point y) ht (φ ≫ ρ).hom.toRingHom
  rw [F.pair_map L (ψ ≫ ρ),X.map_comp,←e'] at hs'
  rw [F.pair_map L (φ ≫ ρ),X.map_comp] at ht'
  exact ht'.unique (h.point (X.map ρ (X.map φ y))) hs'

def stratum (t : X.Pt) : Sig b n := (h.partition t).choose

lemma mem_locus {t : X.Pt} : t ∈ F.locus L σ ↔ h.stratum t = σ :=
  ⟨fun ht => ((h.partition t).choose_spec.2 _ ht).symm,fun e => e ▸ (h.partition t).choose_spec.1⟩

lemma locus_field {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
    (x : X (CommAlgCat.of k K)) :
    Space.point x ⊥ ∈ F.locus L σ ↔ (F.pair L x).HasSig σ := by
  have m {τ : Sig b n} (hτ : (F.pair L x).HasSig τ) : Space.point x ⊥ ∈ F.locus L τ :=
    ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,x,hτ,rfl⟩
  refine ⟨fun h' => ?_,m⟩
  obtain ⟨τ,hτ⟩ := FlagAPI.exists_sig (h.point x)
  exact (h.partition _).unique (m hτ) h' ▸ hτ

lemma locus_pull {f : Y ⟶ X} (u : H.Map G f) :
    (F.pull u).locus (L.pull u) σ = ptMap f ⁻¹' F.locus L σ := by
  ext t
  obtain ⟨_,_,_,_,_,y,rfl⟩ := pointPerfect p t
  rw [Set.mem_preimage,ptMap_point,(h.pull u).locus_field,h.locus_field]
  rfl

lemma stratum_pull {f : Y ⟶ X} (u : H.Map G f) (t) :
    (h.pull u).stratum t = h.stratum (ptMap f t) :=
  (h.pull u).mem_locus.mp (by rw [h.locus_pull]; exact h.mem_locus.mpr rfl)

lemma stable_locus (σ : Sig b n) : G.Stable (F.locus L σ) := by
  intro t
  obtain ⟨_,_,_,_,_,a,rfl⟩ := pointPerfect p t
  rw [ptMap_point,ptMap_point,h.locus_field,h.locus_field]
  exact flags.arrow (h.point (G.src.app a)) (F.pair_act L a)

lemma isClosed_stratum {S : Set (Sig b n)} (hS : IsLowerSet S) :
    IsClosed (h.stratum ⁻¹' S) := by
  rw [← isOpen_compl_iff]
  refine pt_isOpen_perfect p _ fun A _ x => ?_
  obtain ⟨I,hI⟩ := flags.closed (h.point x) S hS
  have eq : Space.point x ⁻¹' (h.stratum ⁻¹' S) = PrimeSpectrum.zeroLocus (I : Set A) := by
    ext t
    obtain ⟨K,_,_,_,_,φ,rfl⟩ := residuePerfect p t
    change h.stratum (Space.point x _) ∈ S ↔ I ≤ RingHom.ker φ.hom.toRingHom
    rw [← point_map,← hI, F.pair_map L φ]
    simp only [← h.locus_field (X.map φ x), h.mem_locus]
    simp
  rw [Set.preimage_compl,eq]
  exact (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

lemma hasSig_iff [PerfectRing A p] (x : X A) :
    (F.pair L x).HasSig σ ↔ ∀ t, Space.point x t ∈ F.locus L σ := by
  constructor
  · intro hs t
    obtain ⟨_,_,_,_,_,φ,rfl⟩ := residuePerfect p t
    rw [← point_map,h.locus_field,← F.pair_map]
    exact flags.map (h.point x) hs _
  intro hs
  apply flags.field (h.point x)
  intro K _ _ _ φ
  let := (φ.comp (algebraMap k A)).toAlgebra
  let ψ : A ⟶ CommAlgCat.of k K := CommAlgCat.ofHom { φ with commutes' := fun _ => rfl }
  have := hs (primeMap ψ ⊥)
  rw [← point_map,h.locus_field,← F.pair_map] at this
  exact this

end Action.Margin
end OAI.NumberTheory.Langlands.LatticeModifications.Hasse
