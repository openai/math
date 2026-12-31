module

public import OAI.NumberTheory.Langlands.LatticeModifications.Branch

/-! # Levels for markers -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k}
variable {σ : Equiv.Perm E} {w : List (Step n E)}
variable {a : ℕ} {t t' t'' l l' l'' : ℕ∞} {Y : Space k}

namespace MarkRange

variable (w a) in
def threshold := 2 * (a + w.length) + 1

variable (a) in
def level (q : ℕ) := q + a + a

variable (w a) in
def start := level a (threshold w a)

lemma increase (h : MarkRange w a t l) (hl : l ≤ l') : MarkRange w a t l' :=
  ⟨h.path, h.clutch.trans hl⟩

lemma smaller (h : MarkRange w a t l) {b : ℕ} (hb : b ≤ a) : MarkRange w b t l :=
  ⟨(Nat.cast_le.mpr (by omega)).trans h.path, (by
    have : (b : ℕ∞) ≤ a := Nat.cast_le.mpr hb
    exact (add_le_add (add_le_add le_rfl this) this).trans h.clutch)⟩

lemma le (h : MarkRange w a t l) : t ≤ l :=
  le_trans ((le_self_add (a := t)).trans le_self_add) h.clutch

lemma pos (h : MarkRange w a t l) : 0 < t :=
  lt_of_lt_of_le (Nat.cast_pos.mpr (by omega)) h.path

lemma level_iff {q : ℕ} :
    MarkRange w a q l ↔ threshold w a ≤ q ∧ (level a q : ℕ∞) ≤ l := by
  simp only [threshold, level, Nat.cast_add]
  exact ⟨fun h => ⟨Nat.cast_le.mp h.path,h.clutch⟩,
    fun h => ⟨Nat.cast_le.mpr h.1,h.2⟩⟩

lemma start_iff :
    MarkRange w a (threshold w a) l ↔ (start w a : ℕ∞) ≤ l := by simp [level_iff, start]

lemma start_le (h : MarkRange w a t l) : (start w a : ℕ∞) ≤ l := by
  simp only [start, level, Nat.cast_add]
  exact (add_le_add (add_le_add h.path le_rfl) le_rfl).trans h.clutch

lemma top : MarkRange w a ⊤ ⊤ := ⟨le_top, le_top⟩

end MarkRange

namespace uBranch

variable (f : Y ⟶ marked p k σ w)

def lowerOver (ht : t' ≤ t) (hl : l' ≤ l) : over t l f ⟶ over t' l' f :=
  pb.lift (pb.fst .. ≫ lower p k σ w ht hl) (pb.snd ..) (by
    rw [Category.assoc, lower_result]; exact (pb.isPullback ..).w)

@[reassoc (attr := simp)]
lemma lowerOver_fst (ht : t' ≤ t) (hl : l' ≤ l) :
    lowerOver f ht hl ≫ pb.fst .. = pb.fst .. ≫ lower p k σ w ht hl := rfl

@[reassoc (attr := simp)]
lemma lowerOver_snd (ht : t' ≤ t) (hl : l' ≤ l) :
    lowerOver f ht hl ≫ pb.snd .. = pb.snd .. := rfl

@[reassoc (attr := simp)]
lemma lowerOver_project (ht : t' ≤ t) (hl : l' ≤ l) :
    lowerOver f ht hl ≫ project .. = project .. ≫ returnLeg.lower _ _ _ hl := by
  simp [project]

@[simp]
lemma lowerOver_refl : lowerOver f (le_refl t) (le_refl l) = 𝟙 _ :=
  (pb.isPullback ..).hom_ext (by simp) (by simp)

@[reassoc (attr := simp)]
lemma lowerOver_lowerOver (ht : t' ≤ t) (hl : l' ≤ l) (ht' : t'' ≤ t') (hl' : l'' ≤ l') :
    lowerOver f ht hl ≫ lowerOver f ht' hl' = lowerOver f (ht'.trans ht) (hl'.trans hl) :=
  (pb.isPullback ..).hom_ext (by simp) (by simp)

lemma lowerOver_isPullback (ht : t' ≤ t) (hl : l' ≤ l) :
    IsPullback (pb.fst ..) (lowerOver f ht hl) (lower p k σ w ht hl) (pb.fst ..) :=
  .of_bot (by rw [lower_result, lowerOver_snd]; exact pb.isPullback _ _)
    rfl (pb.isPullback ..)

variable (t l)

def portal : over t l f ⟶ Y ×ₛ latSpace p k n E :=
  Space.prod.lift (pb.snd ..) (project .. ≫ returnLeg.base ..)

@[reassoc (attr := simp)]
lemma portal_fst : portal t l f ≫ Space.prod.fst = pb.snd .. := rfl

@[reassoc (attr := simp)]
lemma portal_snd : portal t l f ≫ Space.prod.snd = project .. ≫ returnLeg.base .. := rfl

variable {t l}

@[reassoc (attr := simp)]
lemma lowerOver_portal (ht : t' ≤ t) (hl : l' ≤ l) :
    lowerOver f ht hl ≫ portal .. = portal .. := by
  apply Space.hom_ext
  intro A x
  rfl

end uBranch
end OAI.NumberTheory.Langlands.LatticeModifications

