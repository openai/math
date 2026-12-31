module

import OAI.NumberTheory.Langlands.LatticeModifications.LatPerfect
public import OAI.NumberTheory.Langlands.LatticeModifications.Internal

/-!
# Shifting an iso-jet to start at a nearby lattice
-/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.isoJet
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {l m : ℕ∞} {A B : CommAlgCat.{0} k} [Finite E] {T : Space k}

variable {j : isoJet p k n E l A} {L M : latSpace p k n E A}

variable (m j M) in
@[expose] def CanShift : Prop :=
  ∃ a, Within a ((src ..).app j) M ∧ m + a + a ≤ l

omit [Finite E] in
lemma CanShift.map (φ : A ⟶ B) (h : CanShift m j M) :
    CanShift m ((isoJet ..).map φ j) ((latSpace ..).map φ M) := by
  obtain ⟨a,w,e⟩ := h
  exact ⟨a,by rw [Hom.naturality]; exact w.map (latSpace.shrinkHom_map _),e⟩


private lemma exists_shift (h : CanShift m j M) :
    ∃ x : isoJet p k n E m A, ∀ ⦃B⦄ (φ : A ⟶ B) L g,
      (isoJet ..).map φ j = ofGauge l L g →
      (isoJet ..).map φ x = ofGauge m ((latSpace ..).map φ M) g := by
  refine Exists.imp (fun _ hx => @fun _ φ L g e => hx φ _ ⟨L,g,e,rfl⟩) (Zariski.exists_point
    (fun φ y => ∃ L g, (isoJet ..).map φ j = ofGauge l L g ∧
      y = ofGauge m ((latSpace ..).map φ M) g) ?_ ?_ ?_)
  · rintro _ _ ψ φ _ ⟨L,g,e,rfl⟩
    rw [map_ofGauge, Space.map_comp, Space.map_comp, e, map_ofGauge]
    exact ⟨_,_,rfl,rfl⟩
  · rintro _ φ _ _ ⟨L,g,e,rfl⟩ ⟨L',g',e',rfl⟩
    have ej := e.symm.trans e'
    have ell := congrArg (src ..).app ej
    rw [src_ofGauge, src_ofGauge] at ell
    subst L'
    obtain ⟨a,w,le⟩ := h.map φ
    rw [e,src_ofGauge] at w
    exact latSpace.SameJet.nearby ej w le
  · exact (locally_gauge j).mono fun _ ⟨L,g,e⟩ => ⟨_,L,g,e.symm,rfl⟩


variable (m j M) in
/-- Induced jet at nearby source (to the indicated lower precision). -/
def shift (h : CanShift m j M) : isoJet p k n E m A :=
  (exists_shift h).choose

lemma shift_rule (h : CanShift m j M) (φ : A ⟶ B)
    {N : latSpace p k n E B} {g}
    (e : (isoJet ..).map φ j = ofGauge l N g) :
    (isoJet ..).map φ (shift m j M h) = ofGauge m ((latSpace ..).map φ M) g :=
  (exists_shift h).choose_spec _ _ _ e

@[simp] lemma shift_ofGauge (g h) :
    shift m (ofGauge l L g) M h = ofGauge m M g := by
  simpa only [Space.map_id] using shift_rule h (𝟙 A) (Space.map_id ..)

@[simp] lemma src_shift (h : CanShift m j M) :
    (src ..).app (shift m j M h) = M := by
  refine ZariskiSep.eq_of_locEq ((locally_gauge j).mono ?_)
  rintro _ φ ⟨N,g,e⟩
  rw [← Hom.naturality, shift_rule _ _ e.symm, src_ofGauge]

lemma map_shift (φ : A ⟶ B) (h : CanShift m j M) :
    (isoJet ..).map φ (shift m j M h) =
      shift m ((isoJet ..).map φ j) ((latSpace ..).map φ M) (h.map φ) := by
  refine ZariskiSep.eq_of_locEq ((locally_gauge ((isoJet ..).map φ j)).mono ?_)
  rintro _ ψ ⟨N,g,e⟩
  rw [shift_rule _ _ e.symm, ← Space.map_comp, ← Space.map_comp]
  exact shift_rule _ _ ((Space.map_comp ..).trans e.symm)

end OAI.NumberTheory.Langlands.LatticeModifications.isoJet
