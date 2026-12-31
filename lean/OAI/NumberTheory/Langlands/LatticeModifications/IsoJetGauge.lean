module

public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetCore
public import OAI.NumberTheory.Langlands.LatticeModifications.GhostAction
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPerfect
import OAI.NumberTheory.Langlands.LatticeModifications.FrameGhost

/-! # Jet isomorphisms by gauges -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {l m : ℕ∞} {A B : CommAlgCat.{0} k}

namespace isoJet

private def gaugeRule :
    PerfectRule p (latSpace p k n E ×ₛ ghostGauge p k n E) (isoJet p k n E l) :=
  fun x y => ∃ L g, x.1 = Lats.pt L ∧ x.2 = ghostGauge.pt g ∧ y = pt l L g

private lemma validGauge : PerfectRule.Valid (@gaugeRule p _ k _ _ _ n E l) where
  map φ := by
    rintro ⟨_,_⟩ _ ⟨L,g,rfl,rfl,rfl⟩
    exact ⟨_,_,(Lats.pt_map φ _).symm,(ghostGauge.pt_map φ _).symm,map_pt φ _ _⟩
  uniq := by
    rintro A _ x _ _ ⟨L,g,h,s,rfl⟩ ⟨M,g',h',s',rfl⟩
    cases Lats.pt_bijective.injective (h.symm.trans h')
    cases ghostGauge.pt_injective (s.symm.trans s')
    rfl
  domain x := by
    apply ZLocal.of_forall
    intro B φ _
    obtain ⟨_,h⟩ := Lats.pt_bijective.surjective ((latSpace ..).map φ x.1)
    obtain ⟨_,s⟩ := ghostGauge.pt_bijective.surjective ((ghostGauge ..).map φ x.2)
    exact ⟨_,_,_,h.symm,s.symm,rfl⟩


variable [Finite E]

variable (p k n E l) in
def fromGauge : latSpace p k n E ×ₛ ghostGauge p k n E ⟶ isoJet p k n E l :=
  validGauge.lift

@[expose] def ofGauge (l : ℕ∞) (L : latSpace p k n E A) (g : ghostGauge p k n E A) :
    isoJet p k n E l A :=
  (fromGauge ..).app (L,g)

@[simp] lemma fromGauge_app (x : (latSpace p k n E ×ₛ ghostGauge p k n E) A) :
    (fromGauge p k n E l).app x = ofGauge l x.1 x.2 := rfl

@[simp] lemma ofGauge_pt [PerfectRing A p] (L : Lats p n E A) (g) :
    ofGauge l L.pt (ghostGauge.pt g) = pt l L g :=
  validGauge.lift_app ⟨L,g,rfl,rfl,rfl⟩

@[simp] lemma map_ofGauge (φ : A ⟶ B) (L : latSpace p k n E A) (g) :
    (isoJet ..).map φ (ofGauge l L g) =
      ofGauge l ((latSpace ..).map φ L) ((ghostGauge ..).map φ g) :=
  ((fromGauge ..).naturality φ (L,g)).symm

lemma fromGauge_surj : ZarSurj (fromGauge p k n E l) := by
  apply zarSurj_perfect p
  intro A _ x q
  obtain ⟨s,hs,L,g,e⟩ := away x q
  apply Near.of_away hs
  intro B φ
  rw [Space.map_comp, ← e, ← ofGauge_pt, map_ofGauge]
  exact ⟨(_, _), rfl⟩

end isoJet


variable [Finite E]

@[expose] def latSpace.SameJet (l : ℕ∞) (L : latSpace p k n E A)
    (g g' : ghostGauge p k n E A) : Prop :=
  isoJet.ofGauge l L g = isoJet.ofGauge l L g'

@[simp] lemma latSpace.sameJet_pt [PerfectRing A p] (L : Lats p n E A) (g g') :
    SameJet l L.pt (ghostGauge.pt g) (ghostGauge.pt g') ↔ L.SameJet l g g' := by
  rw [SameJet, isoJet.ofGauge_pt, isoJet.ofGauge_pt, isoJet.pt_eq_iff, and_iff_right rfl]

end OAI.NumberTheory.Langlands.LatticeModifications
