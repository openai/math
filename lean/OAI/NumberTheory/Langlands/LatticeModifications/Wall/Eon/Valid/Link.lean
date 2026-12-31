module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Siren

/-!
# Finite-determination linking condition
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space

namespace Eon.Valid

variable {R : Roster} {S T : Shape R} {a b : ℕ} {q r : Eon}
  {A : R.Alg} [PerfectRing A R.p]
  {α β : Type}

/-- How a sheet and a color are read across a palette map: the same
relation on sheets serves for palette picks and for naming by badges.
In the first clause read after arbitrary joint shifts by the rational
loop symmetry group. -/
def Link (h : q.Valid S a) (h' : r.Valid T b) (i : R.I) (j : R.JAll)
    (c : β → Option α)
    (p : (h.reed i α).Y A) (p' : (h'.reed i β).Y A)
    (x : Badge S A) (y : Badge T A) : Prop :=
  ∃ L : h.piece i A → h'.piece i A → Prop,
    (∀ z (k : R.JAll), h.Named i (k • x) z ↔
      ∃ w, L z w ∧ h'.Named i ((j*k) • y) w) ∧
    (∀ z d, palette.Picked p z d ↔
      ∃ w e, c e = some d ∧ L z w ∧ palette.Picked p' w e)

variable (h : q.Valid S a) (h' : r.Valid S a) (e : q ≤ r) (i : R.I)

lemma named_exists_iff [S.RoadAPI] (x : Badge S A) :
    (∃ z, h.Named i x z) ↔ (S.coreSub a i).mem (x.pole.1 i) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨z,hz⟩
    rw [hz.pole]
    exact z.1.1.1.2.property
  · intro hx
    exact ⟨⟨(⟨((x.slip _ _).1 i,⟨_,hx⟩),rfl⟩,_),
      congrFun (congrArg Prod.fst (x.front_slip (t := q.t) h.fits)) i⟩,⟨rfl,rfl⟩⟩

lemma named_lower_iff [S.RoadAPI] (x : Badge S A) (z : h.piece i A) :
    h.Named i x z ↔ ∃ w, (h.lower h' e i).app w = z ∧ h'.Named i x w := by
  constructor
  · intro hz
    obtain ⟨w,hw⟩ := (h'.named_exists_iff i x).mpr ((h.named_exists_iff i x).mp ⟨_,hz⟩)
    exact ⟨w,(hw.lower h' e).unique hz,hw⟩
  · rintro ⟨w,rfl,hw⟩
    exact hw.lower h' e

variable [ReelBase R] [Finite α] [Finite β]

lemma link_down [S.RoadAPI] (hA : IsField A)
    (p : (h'.reed i α).Y A) (x : Badge S A) :
    h.Link h' i 1 some ((h.down h' e i α).f.app p) p x x :=
  ⟨fun z w => (h.lower h' e i).app w = z,
    fun z k => by rw [one_mul]; exact h.named_lower_iff h' e i _ _,
    fun z d => by rw [h.picked_down h' e i hA]; simp [and_comm]⟩

lemma link_fold (c : β → Option α) (hA : IsField A)
    (p : (h.reed i β).Y A) (x : Badge S A) :
    h.Link h i 1 c ((h.fold i c).f.app p) p x x :=
  ⟨fun z w => z = w,
    fun z k => by simp,
    fun z d => by rw [h.picked_fold i c hA]; simp [and_comm]⟩

end Eon.Valid
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
