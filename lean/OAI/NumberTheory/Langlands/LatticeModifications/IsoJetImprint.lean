module

public import OAI.NumberTheory.Langlands.LatticeModifications.FrobGauge
public import OAI.NumberTheory.Langlands.LatticeModifications.Transport
public import OAI.NumberTheory.Langlands.ResidueBundle
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPoints
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPerfect

/-! # Matrix representatives of jets over perfect rings -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.isoJet
open _root_.CategoryTheory AG Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E] {A B : CommAlgCat.{0} k} {l : ℕ∞}

lemma F_follow (d : ℤ) (σ : E ≃ E)
    (j j' : isoJet p k n E l A) (e) (e') :
    (F p k n l d σ).app (follow j j' e) =
      follow ((F p k n l d σ).app j) ((F p k n l d σ).app j') e' := by
  refine ZariskiSep.eq_of_locEq (((locally_gauge j).and (locally_gauge j')).mono ?_)
  rintro B φ ⟨⟨L,g,h⟩,⟨M,k,s⟩⟩
  simp only [← Hom.naturality,map_follow, ← h, ← s, follow_ofGauge,F_ofGauge,
    (ghostGauge.isHom_F ..).mul]

variable [PerfectRing A p] [PerfectRing B p] {g : Gauge n E (Ghost p A)}

def Imprint (j : isoJet p k n E l A) (g : Gauge n E (Ghost p A)) : Prop :=
  ∃ L, j = ofGauge l L (ghostGauge.pt g)

lemma imprint (hl : 0 < l) (j : isoJet p k n E l A) : ∃ g, Imprint j g := by
  obtain ⟨L,g,h⟩ := exists_pt hl j
  exact ⟨g,L.pt,by rw [ofGauge_pt,h]⟩

variable {j : isoJet p k n E l A}

lemma Imprint.follow {j' g'} (h : Imprint j g) (h' : Imprint j' g') (e) :
    Imprint (follow j j' e) (g'*g) := by
  obtain ⟨L,rfl⟩ := h
  obtain ⟨M,rfl⟩ := h'
  exact ⟨L,by rw [follow_ofGauge,map_mul]⟩

lemma Imprint.map (h : Imprint j g) (φ : A ⟶ B) :
    Imprint ((isoJet ..).map φ j) (g.map (Ghost.map φ.hom.toRingHom)) := by
  obtain ⟨L,rfl⟩ := h
  exact ⟨_,by rw [ghostGauge.pt_map,map_ofGauge]⟩

lemma Imprint.carries (h : Imprint j g) (L : latSpace p k n E A) (w) (i : E) :
    (lat.lattice (L i)).gauge (g i) = lat.lattice (carry j L w i) := by
  obtain ⟨_,rfl⟩ := h
  rw [carry_ofGauge]
  apply lat.lattice_eq
  rw [← lat.ghost_pt,lat.pt_lattice]
  rfl

lemma Imprint.agree (h : Imprint j g) {g'} (h' : Imprint j g')
    {L : latSpace p k n E A} {m} (s : CanShift m j L) (i : E) :
    (lat.lattice (L i)).SameJet m (g i) (g' i) := by
  have sh (g) (hg : Imprint j g) : shift m j L s = ofGauge m L (ghostGauge.pt g) := by
    obtain ⟨_,eq⟩ := hg
    simp only [eq,shift_ofGauge]
  have e : latSpace.SameJet m L (ghostGauge.pt g) (ghostGauge.pt g') :=
    (sh _ h).symm.trans (sh _ h')
  let N : Lats p n E A := fun i => lat.lattice (L i)
  have he : N.pt = L := funext fun _ => lat.pt_lattice _
  rw [← he, latSpace.sameJet_pt] at e
  exact e i

omit [Finite E] [PerfectRing A p] in
lemma canShift_v {w : List (Step n E)} {c : chain p k w A} (e : (src ..).app j = c.src)
    {m} (le : m + w.length + w.length ≤ l) (i : ℕ) : CanShift m j (c.v i) := by
  by_cases hi : w.length ≤ i
  · rw [c.v_last i hi]
    exact canShift_tgt e le
  refine ⟨_, ?_, le⟩
  rw [e]
  exact (c.within_v (fun _ _ _ => latSpace.Edge.near) i).mono (by omega)

end OAI.NumberTheory.Langlands.LatticeModifications.isoJet
