module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ChartStage
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedLocal
public import OAI.NumberTheory.Langlands.LatticeModifications.ClosedMarkerAPI.ClosedLift
public import OAI.NumberTheory.Langlands.PerfectionPullback
import OAI.NumberTheory.Langlands.AG.RedCore
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Inspection

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape MulOpposite Rain
variable {R : Roster} {S : Shape R} {D : Setting R} {r : Reed S} {A B : R.Alg}

namespace SetFlat

variable [PerfectRing A R.p]
open PrimeSpectrum

-- Perfect quotient ring of a closed locus, as in AG.PerfectionClosed
private lemma closedRing (W : Set (PrimeSpectrum A)) (h : IsClosed W) :
    ∃ (T : R.Alg) (_ : PerfectRing T R.p) (π : A ⟶ T),
      Function.Surjective π ∧ (∀ p, primeMap π p ∈ W) ∧
      ∀ (B : R.Alg) [PerfectRing B R.p] (φ : A ⟶ B), (∀ p, primeMap φ p ∈ W) →
        ∃ ψ, π ≫ ψ = φ := by
  obtain ⟨T,π,s,e⟩ := exists_quotient (vanishingIdeal W)
  refine ⟨T,⟨?_,?_⟩,π,s,?_,?_⟩
  · apply (injective_iff_map_eq_zero (pfrob T R.p)).mpr
    intro t z
    obtain ⟨a,rfl⟩ := s t
    change a ∈ RingHom.ker π.hom
    have m : a^R.p ∈ vanishingIdeal W := by
      rw [← e,RingHom.mem_ker,map_pow]
      exact z
    rw [e,mem_vanishingIdeal]
    exact fun p hp => p.isPrime.mem_of_pow_mem _ ((mem_vanishingIdeal ..).mp m _ hp)
  · intro t
    obtain ⟨a,rfl⟩ := s t
    obtain ⟨u,rfl⟩ := (pfrobEquiv A R.p).surjective a
    exact ⟨_,(map_pow π.hom u _).symm⟩
  · intro p
    rw [← h.closure_eq,← zeroLocus_vanishingIdeal_eq_closure,← e]
    intro a ha
    change π.hom a ∈ p.asIdeal
    rw [show π.hom a = 0 from ha]
    exact p.asIdeal.zero_mem
  · intro B _ φ k
    have := isReduced_of_pfrob_bij R.p B
    refine (ker_le_iff_factor s φ).mp ?_
    rw [e]
    intro a ha
    rw [RingHom.mem_ker]
    apply IsNilpotent.eq_zero
    rw [← mem_nilradical,nilradical_eq_iInf,Ideal.mem_iInf]
    exact fun p => (mem_vanishingIdeal ..).mp ha _ (k p)

private def FullAt (x : S.atlas ⊤ A) (i : R.I) :=
  ∀ {B : R.Alg} [PerfectRing B R.p] (φ : A ⟶ B),
    (∀ p, point ((uAtlas ..).map φ (S.fileSlot x i)) p ∈ uAtlas.basic _ _ _ _ _) →
    S.Markable ((S.atlas ⊤).map φ x) i

omit [PerfectRing A R.p] in
private lemma fullOf (x : S.atlas ⊤ A) (i : R.I)
    (m : Marker (S.fileSlot x i)) : FullAt x i := by
  intro B _ φ k
  obtain ⟨g,h,-⟩ := S.exists_ticket ((S.atlas ⊤).map φ x) i (m.pick φ k)
    (by rw [m.atlas_pick]; exact (Hom.naturality ..).symm)
  exact ⟨g,h⟩

private lemma filled [LocalMarkerAPI R.p R.k R.n R.E] (x : S.atlas ⊤ A) :
    WithCover fun _ _ φ => ∀ i, FullAt ((S.atlas ⊤).map φ x) i := by
  apply cover_many
  · intro B C _ _ φ g i h T _ ψ k
    rw [Space.map_comp,← Space.map_comp _ g ψ]
    refine h _ ?_
    rw [Space.map_comp] at k
    simp only [fileSlot,Hom.naturality] at k
    rwa [Space.map_comp,fileSlot,Hom.naturality]
  · intro B _ φ i
    obtain ⟨C,g,_,hg,hg',⟨m⟩⟩ := LocalMarkerAPI.choose (S.fileSlot ((S.atlas ⊤).map φ x) i)
    exact ⟨C,inferInstance,g,hg,hg',fullOf _ _ (by
      rw [Space.map_comp,fileSlot,Hom.naturality]
      exact m)⟩

variable [BasicMarkAPI R.p R.k R.n R.E] [MarkerAPI R.p R.k R.n R.E]
    [ClosedMarkerAPI R.p R.k R.n R.E]

private lemma closedSlot (σ : Equiv.Perm R.E) (w : List (Step R.n R.E)) :
    IsClosed (uAtlas.basic R.p R.k σ w ⊤) := by
  obtain ⟨a,h⟩ := BasicMarkAPI.bound (p := R.p) (k := R.k) σ w
  rw [h.basic_eq MarkRange.top]
  exact (ClosedMarkerAPI.integral ..).universallyClosed.isClosed_range

private lemma swatch (x : S.atlas ⊤ A) (i : R.I) (h : FullAt x i) :
    Nonempty (Swatch x i) := by
  obtain ⟨T,_,π,s,m,q⟩ := closedRing
    (point (S.fileSlot x i) ⁻¹' uAtlas.basic _ _ _ _ _) (by
      apply IsClosed.preimage (continuous_point _)
      apply closedSlot (R := R))
  obtain ⟨g,z⟩ := h π fun p => by rw [point_map]; exact m p
  refine ⟨⟨_,π,s,g,z,fun f hit => q _ f fun p => ?_⟩⟩
  rw [Set.mem_preimage, ← point_map,fileSlot, ← Hom.naturality]
  exact S.basic_of_markable _ _ hit p

lemma stock (aff : IsAffine (S.atlas ⊤)) [IsPerfect R.p (S.atlas ⊤)]
    [LocalMarkerAPI R.p R.k R.n R.E] : Nonempty (SetFlat S) := by
  obtain ⟨C,⟨e⟩⟩ := aff
  have := (isPerfect_spec R.p C).mp ((OpenImm.of_isIso e.hom).isPerfect _)
  let x := e.hom.app (𝟙 C)
  obtain ⟨B,_,g,k,s,m⟩ := filled x
  refine ⟨⟨_,_,⟨C,this,x,g,?_,k,s,rfl⟩,fun i => (swatch _ _ (m i)).some⟩⟩
  change ∀ _, Function.Bijective (ofPoint (e.hom.app (𝟙 C))).app
  rw [ofPoint_app_id,← Space.isIso_iff_bijective]
  infer_instance

end SetFlat
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
