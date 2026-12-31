module

public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeLaws
public import OAI.NumberTheory.Langlands.LatticeModifications.Bundle
public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Linear
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPerfect
import OAI.NumberTheory.Langlands.LatticeModifications.FrameGhost

/-! # The bottom and top level -/

public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lat

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {R : Type} [CommRing R]

lemma jet_top_injective (L : Lat p n R) : Function.Injective (L.jet ⊤) := by
  obtain ⟨d,v,f,hf⟩ := L.rank.toFiniteProjective.exists_dual_basis
  intro x y h
  rw [← hf x, ← hf y]
  refine Finset.sum_congr rfl fun i _ => ?_
  suffices e : (f i) x = (f i) y by rw [e]
  obtain ⟨g,hg⟩ := (L.isBC_jet ⊤ (JetRing.of.toSemilinearMap.comp (f i))).exists
  exact JetRing.topEquiv.injective ((hg x).symm.trans ((congrArg g h).trans (hg y)))

variable [AG.ZeroCast R p] [PerfectRing R p]

lemma SameJet.top {L : Lat p n R} {g g'} (h : L.SameJet ⊤ g g') : g = g' := by
  apply MatUnit.aut.injective
  apply LinearEquiv.toLinearMap_injective
  refine L.isBC.ext fun x => ?_

  change MatUnit.aut g x.val = MatUnit.aut g' x.val
  rw [← gaugeEquiv_val g h.tgt, ← gaugeEquiv_val g' rfl]
  apply congrArg
  apply jet_top_injective
  rw [← gaugeJet_jet, ← gaugeJet_jet, (gaugeJet_eq_iff ..).mpr h]

end OAI.NumberTheory.Langlands.LatticeModifications.Lat

namespace OAI.NumberTheory.Langlands.LatticeModifications.isoJet
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {l m : ℕ∞} {A B : CommAlgCat.{0} k} [Finite E]

set_option backward.isDefEq.respectTransparency.types false in
instance : IsIso (fromGauge p k n E ⊤) := by
  apply PerfectEquiv.isIso (p := p)
  intro A _
  constructor
  · rintro ⟨L,a⟩ ⟨M,b⟩ e
    obtain ⟨L,rfl⟩ := Lats.pt_bijective.surjective L
    obtain ⟨M,rfl⟩ := Lats.pt_bijective.surjective M
    obtain ⟨a,rfl⟩ := ghostGauge.pt_bijective.surjective a
    obtain ⟨b,rfl⟩ := ghostGauge.pt_bijective.surjective b
    simp only [fromGauge_app, ofGauge_pt, pt_eq_iff] at e
    have : a = b := funext fun i => (e.2 i).top
    rw [e.1,this]
  · intro x
    obtain ⟨L,g,rfl⟩ := exists_pt (by simp) x
    exact ⟨(_, _), ofGauge_pt L g⟩



lemma ends_zarSurj : ZarSurj (ends p k n E l) := by
  rintro A ⟨L,M⟩
  have F := frame.zarSurj (p := p) (k := k) (n := n) (E := E) (l := ⊤)
  refine ((F L).and (F M)).mono ?_
  rintro B φ ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  obtain ⟨g,rfl⟩ := (frame.ghost_bijective x).surjective y
  refine ⟨ofGauge l ((frame.proj ..).app x) g, ?_⟩
  apply Prod.ext
  · exact (src_ofGauge ..).trans hx
  · exact (tgt_ofGauge ..).trans ((frame.ghost_proj g x).symm.trans hy)

instance : IsIso (ends p k n E 0) := by
  refine ZarEquiv.isIso ⟨?_,ends_zarSurj⟩
  let f := ends p k n E 0
  have e : pb.fst f f = pb.snd f f := by
    refine PerfectLocal.hom_ext p fun _ _ z => ?_
    exact zero_ext (congrArg Prod.fst z.property) (congrArg Prod.snd z.property)
  intro A x y h
  have : x = y := congrArg (·.app ⟨(x,y),h⟩) e
  exact ZLocal.of_forall fun _ => by rw [this]

lemma lower_zarSurj (h : m ≤ l) :
    ZarSurj (lower h : isoJet p k n E l ⟶ _) :=
  fun _ x => (locally_gauge x).mono fun _ ⟨_,_,e⟩ =>
    ⟨_, (lower_ofGauge ..).trans e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.isoJet
