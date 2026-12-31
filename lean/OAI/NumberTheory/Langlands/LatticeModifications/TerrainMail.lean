module

public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Climate

/-!
# Year-addressed physical packets

Expression of Concert at one placement (`Terrain`) and one ambient word
(of sigils). These are **unpruned**, the most frequent application.
In particular the PP ambient bundle and rectangle need no deck parameters
or microscopes beside the sigils themselves. The expressions used at the
word are compatible with specializing to a design at one era.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply

namespace Sigils

/-- Schedule-independent pose offset requirement for all sigils.
Use with a larger pose by restricting. -/
def Admissible (w : Sigils) {F : Type} [Field F] [NumberField F] (S : FieldSetup F)
    (o : Badge → Offset S.n F) : Prop :=
  ∀ i ∈ w, o i.1 ∈ S.chart.cube (i.1.chip.side (zoomMicro i.2))

open Classical in
def zoom (w : Sigils) (b : Badge) : ℕ :=
  if h : ∃ k, (b, k) ∈ w then h.choose else 0

abbrev micro (w : Sigils) := (Terrain.lens w.zoom).micro
def mass (w : Sigils) : ℝ := w.forget.mass w.micro

lemma mass_pos (w : Sigils) : 0 < w.mass := w.forget.mass_pos w.micro

end Sigils

namespace Terrain

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}

/-- Microscopic scale of the word at this placement. -/
def unit (t : Terrain l y) (q : Gears) (w : Sigils) : ℝ :=
  w.forget.unit q t.sched Badge.chip w.micro


lemma unit_pos (t : Terrain l y) (q : Gears) (w : Sigils) : 0 < t.unit q w :=
  w.forget.unit_pos ..

/-- Tier and offset for a pose on any slots. -/
def Allows (t : Terrain l y) (w : Sigils) (n : ℕ) {Z} (P : t.venue.Pose Z) : Prop :=
  P.Tier n ∧ w.Admissible S P.offset

theorem Allows.mono {t : Terrain l y} {w w' : Sigils} {n n' : ℕ}
    {Z} {P : t.venue.Pose Z} (h : t.Allows w n P) (hw : w' ⊆ w) (hn : n ≤ n') :
    t.Allows w' n' P :=
  ⟨h.1.mono hn, fun _ hi => h.2 _ (hw hi)⟩

end Terrain

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {K : LabelKit}

/-- Physical label of the library at a word. -/
abbrev address (S : FieldSetup F) (R : RateAtlas K) (w : Sigils) :=
  S.chassis.cloth R Badge.chip (fun i => zoomMicro i.2) ⊤ w

variable [gg : GenericKit.{0}] {R : RateAtlas K} {C : Ac.{0}}
  [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

abbrev Vox.parcel (D : Vox R p C) (S : FieldSetup F) (w : Sigils) : FB C :=
  D.wire (address S R w)

abbrev Vox.rect (D : Vox R p C) (t : Terrain l y) (w : Sigils)
    {Z} (P : t.venue.Pose Z) : Sb (gen C (D.parcel S w)) :=
  D.panelCut Badge.chip (fun i => zoomMicro i.2) ⊤ t.sched P w


section

omit gg

namespace Sigils

variable (A : Badges) (z : Badge → ℕ)

lemma zoom_withZoom {b} (h : b ∈ A) : (A.withZoom z).zoom b = z b := by
  have hex : ∃ k, (b, k) ∈ A.withZoom z := ⟨_, Badges.mem_withZoom.mpr ⟨h, rfl⟩⟩
  rw [zoom, dite_eq_left hex]
  exact (Badges.mem_withZoom.mp hex.choose_spec).2.symm

lemma micro_withZoom {b} (h : b ∈ A) :
    (A.withZoom z).micro b = zoomMicro (z b) :=
  congrArg zoomMicro (zoom_withZoom A z h)

lemma mass_withZoom : (A.withZoom z).mass = A.mass (Terrain.lens z).micro := by
  simp only [mass, Badges.forget_withZoom, Badges.mass]
  exact Finset.prod_congr rfl (fun _ hb => congrArg Micro.mass (micro_withZoom A z hb))

end Sigils


private lemma unit_congr_micro {α : Type} (q : Gears) (d : ℕ) (a : Finset α)
    (g : α → ℝ) (c : α → Chip) {x y : α → Micro}
    (h : ∀ i ∈ a, x i = y i) : q.unit d a g c x = q.unit d a g c y := by
  unfold Gears.unit
  split
  · refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i hi => by rw [h i hi])
    refine congrArg (fun x : ℝ ×ₗ ℝ => (ofLex x).2) ?_
    exact Finset.sup'_congr _ rfl fun i hi => by rw [h i hi]
  · rfl

namespace Terrain
variable (t : Terrain l y) (A : Badges) (z : Badge → ℕ)

lemma unit_withZoom (q : Gears) :
    t.unit q (A.withZoom z) = A.unit q t.sched Badge.chip (lens z).micro := by
  unfold unit
  rw [Badges.forget_withZoom]
  exact Finset.prod_congr rfl fun _ _ =>
    unit_congr_micro _ _ _ _ _ fun _ h =>
      Sigils.micro_withZoom A z (Badges.mem_atSlot.mp h).1

lemma allows_withZoom (n : ℕ) {Z} (P : t.venue.Pose Z) :
    t.Allows (A.withZoom z) n P ↔ P.Tier n ∧ P.Inside Badge.chip (lens z).micro A := by
  refine and_congr_right fun _ => ⟨fun h b hb => ?_, fun h i hi => ?_⟩
  · exact h (b, z b) (Badges.mem_withZoom.mpr ⟨hb, rfl⟩)
  · rcases i with ⟨_,_⟩
    obtain ⟨hm, rfl⟩ := Badges.mem_withZoom.mp hi
    exact h _ hm


variable {I : Type} (T : I → Terrain l y) (z' : I → Badge → ℕ) (i : I)

lemma land_allows (n : ℕ) (P : (land T t z').poses A i) :
    (land T t z').Allows A n i P ↔ (T i).Allows ((land T t z').word A i) n P := by
  erw [show (land T t z').word A i = A.withZoom (z' i) from rfl, allows_withZoom]
  exact ⟨fun h => ⟨h.tier, h.inside⟩, fun h => ⟨h.1,h.2⟩⟩

end Terrain
end

namespace Terrain
variable (t : Terrain l y) (A : Badges)
  {I : Type} (T : I → Terrain l y) (z' : I → Badge → ℕ) (i : I)


lemma land_cut (D : Vox R p C) (P : (land T t z').poses A i) :
    (land T t z').cut D ⊤ A i P = D.rect (T i) ((land T t z').word A i) P := rfl

lemma rect_restrict (D : Vox R p C) (w : Sigils)
    {Z Z'} (P : t.venue.Pose Z) (h : Z' ⊆ Z)
    (s : ∀ i ∈ w, i.1.slot ∈ Z') :
    D.rect t w (P.restrict h) = D.rect t w P :=
  D.panelCut_restrict _ _ _ _ P h s

end Terrain

end OAI.NumberTheory.Langlands.LatticeModifications
