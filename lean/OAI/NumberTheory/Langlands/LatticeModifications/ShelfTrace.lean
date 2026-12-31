module

public import OAI.NumberTheory.Langlands.Fr.Trace
public import OAI.NumberTheory.Langlands.LatticeModifications.Shelf
public import OAI.NumberTheory.Langlands.LatticeModifications.Coset.Close

/-!
# How inclusion and equivalence pass through block sums
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Fr Matrix

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {n : ℕ} {E B : Type}

local notation "R" => FrameC p
local notation "A" => AinfC p

namespace Shelf

variable (s : Shelf ι n E B)
  (x y : B → Gauge n E (FrameC p))

lemma subAt_fill (d) :
    SubAt d (s.fill x) (s.fill y) ↔ ∀ b e, SubAt d (x b e) (y b e) := by
  rw [SubAt, ← map_inv, ← map_mul]
  constructor
  · intro h b e i j
    have := h (s.strip b e i) (s.strip b e j)
    rw [fill_diag] at this
    exact this
  · intro h i j
    induction i,j using s.entry_induction
    case diag b e i j => rw [fill_diag]; exact h b e i j
    case row hi => rw [fill_row _ _ hi]; split; exact isInt_one; exact isInt_zero
    case other hj => rw [fill_other _ _ hj]; exact isInt_zero

lemma mate_fill (d) :
    Mate d (s.fill x) (s.fill y) ↔ ∀ b e, Mate d (x b e) (y b e) := by
  simp [Mate, forall_and, subAt_fill]

lemma fill_injective {T : Type} [CommRing T] :
    Function.Injective (s.fill («R» := T)) := by
  intro x y h
  ext b e i j
  rw [← fill_diag s x, ← fill_diag s y, h]

lemma twin_fill (d) :
    Twin d (s.fill x) (s.fill y) ↔ ∀ b e, Twin d (x b e) (y b e) := by
  rw [Twin, map_fill, map_fill, s.fill_injective.eq_iff]
  exact funext_iff.trans (forall_congr' fun _ ↦ funext_iff)

end Shelf

lemma Gauge.congr_iff_twin (x y : Gauge n E R) (d) :
    Gauge.Congr (ideal p d) x y ↔ ∀ e, Twin d (x e) (y e) :=
  funext_iff

lemma mate_map_integral (x : GL ι A) (d) :
    Mate d (GeneralLinearGroup.map (algebraMap A R) x) 1 := by
  rw [mate_one_iff, ← map_inv]
  exact ⟨fun _ _ ↦ isInt_algebraMap _, fun _ _ ↦ isInt_algebraMap _⟩

lemma Coset.Close.mate {x y : Gauge n E R} {d}
    (h : Close (ideal p d) (mk A x) (mk A y)) (e) :
    Mate d (x e) (y e) := by
  obtain ⟨z,hz⟩ := close_mk.mp h
  exact ((mate_map_integral (z e) _).unit _).symm.trans
    (((Gauge.congr_iff_twin ..).mp hz e).mate)

end OAI.NumberTheory.Langlands.LatticeModifications
