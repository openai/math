module

public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetShift
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect

/-! # Carrying lattices by an iso-jet -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.isoJet
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {l m : ℕ∞} {A B : CommAlgCat.{0} k} {j : isoJet p k n E l A} {L M : latSpace p k n E A}

abbrev CanCarry (j : isoJet p k n E l A) (M) := CanShift 0 j M

lemma canCarry {a : ℕ} (w : Within a ((src ..).app j) M) (le : (a : ℕ∞) + a ≤ l) :
    CanCarry j M := ⟨a,w,by simpa using le⟩

lemma CanShift.canCarry (h : CanShift m j M) : CanCarry j M := by
  obtain ⟨a,w,e⟩ := h
  exact isoJet.canCarry w ((add_le_add_left (le_add_self) _).trans e)

lemma canCarry_src (j : isoJet p k n E l A) : CanCarry j ((src ..).app j) :=
  canCarry (Within.refl 0 _) (by simp)

variable [Finite E]

variable (j M) in
@[expose] def carry (h : CanCarry j M) : latSpace p k n E A :=
  (tgt ..).app (shift 0 j M h)

@[simp] lemma carry_ofGauge (g h) :
    carry (ofGauge l L g) M h = (latSpace.ghostAc ..).act g M := by simp [carry]

lemma map_carry (φ : A ⟶ B) (h : CanCarry j M) :
    (latSpace ..).map φ (carry j M h) =
      carry ((isoJet ..).map φ j) ((latSpace ..).map φ M) (h.map φ) := by
  rw [carry,← Hom.naturality,map_shift]; rfl


lemma carry_rule (φ : A ⟶ B) (h : CanCarry j M)
    {N : latSpace p k n E B} {g} (e : (isoJet ..).map φ j = ofGauge l N g) :
    (latSpace ..).map φ (carry j M h) =
      (latSpace.ghostAc ..).act g ((latSpace ..).map φ M) := by
  rw [carry,← Hom.naturality,shift_rule _ _ e,tgt_ofGauge]

@[simp] lemma tgt_shift (h : CanShift m j M) :
    (tgt ..).app (shift m j M h) = carry j M h.canCarry := by
  refine ZariskiSep.eq_of_locEq ((locally_gauge j).mono ?_)
  rintro _ φ ⟨L,g,e⟩
  rw [carry_rule _ _ e.symm, ← Hom.naturality, shift_rule _ _ e.symm,tgt_ofGauge]

@[simp] lemma carry_src (h : CanCarry j ((src ..).app j)) :
    carry j ((src ..).app j) h = (tgt ..).app j := by
  refine ZariskiSep.eq_of_locEq ((locally_gauge j).mono ?_)
  rintro _ φ ⟨L,g,e⟩
  rw [carry_rule _ _ e.symm, ← Hom.naturality, ← Hom.naturality, ← e, src_ofGauge, tgt_ofGauge]

lemma edge_carry {s : Step n E} (hs : latSpace.Edge s L M)
    (h : CanCarry j L) (h' : CanCarry j M) :
    latSpace.Edge s (carry j L h) (carry j M h') := by
  refine latSpace.edge_local ((locally_gauge j).mono ?_)
  rintro _ φ ⟨N,g,e⟩
  rw [carry_rule _ _ e.symm, carry_rule _ _ e.symm]
  exact (latSpace.mapEdge φ hs).ghost _

lemma within_carry {a} (hw : Within a L M)
    (h : CanCarry j L) (h' : CanCarry j M) :
    Within a (carry j L h) (carry j M h') := by
  refine latSpace.within_local ((locally_gauge j).mono ?_)
  rintro _ φ ⟨N,g,e⟩
  rw [carry_rule _ _ e.symm, carry_rule _ _ e.symm]
  exact (hw.map (latSpace.shrinkHom_map _)).map (latSpace.shrinkHom_ghost _)

end OAI.NumberTheory.Langlands.LatticeModifications.isoJet
