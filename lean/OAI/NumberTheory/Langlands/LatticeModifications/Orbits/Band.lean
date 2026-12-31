module

public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Arithmetic

/-! # Digit windows -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type} {R S : Type}
  [CommRing R] [PerfectRing R p] [ZeroCast R p] [CommRing S] [PerfectRing S p] [ZeroCast S p]

/-- Rectangular congruence lattice on Lie coordinates. -/
@[expose] def box (lo : Entries n E → ℤ) : AddSubgroup (MatFamily n E (Laurent p R)) where
  carrier := {X | ∀ a, (entries X a).Fil (lo a)}
  add_mem' := fun h h' a => (h a).add (h' a)
  zero_mem' := fun _ => Laurent.zero_fil _
  neg_mem' := fun h a => (h a).neg

lemma box_mono {lo hi : Entries n E → ℤ} (le : lo ≤ hi) :
    box (p := p) (R := R) hi ≤ box lo :=
  fun _ h a => (h a).weaken (le a)

lemma box_const {X : MatFamily n E (Laurent p R)} {l : ℤ} :
    X ∈ box (fun _ => l) ↔ X.Fil l :=
  ⟨fun h e i j => h (e,i,j), fun h a => h a.1 a.2.1 a.2.2⟩

variable (lo hi : Entries n E → ℤ)

abbrev Band := (a : Entries n E) × Set.Ico (lo a) (hi a)

lemma card_band [Fintype E] : Nat.card (Band lo hi) = ∑ a, (hi a - lo a).toNat := by
  classical
  simp [Band, Nat.card_eq_fintype_card]

@[expose] def scan (X : MatFamily n E (Laurent p R)) : Band lo hi → R :=
  fun b => (entries X b.1).digit b.2


@[simp] lemma scan_zero :
    scan (p := p) (R := R) lo hi 0 = 0 := by ext; exact Laurent.digit_zero ..

lemma scan_eq {X Y : MatFamily n E (Laurent p R)} (hX : X ∈ box lo) (hY : Y ∈ box lo) :
    scan lo hi X = scan lo hi Y ↔ X - Y ∈ box hi := by
  refine ⟨fun h a => Laurent.fil_sub_iff.mpr ?_, ?_⟩
  · intro i hi
    rcases lt_or_ge i (lo a) with hl|hl
    · exact (hX a _ hl).trans (hY a _ hl).symm
    · exact congrFun h ⟨a, i, hl, hi⟩
  · rintro h; funext ⟨a,i⟩
    exact Laurent.fil_sub_iff.mp (h a) _ i.property.2

lemma scan_map (X : MatFamily n E (Laurent p R)) (f : R →+* S) :
    scan lo hi (MatFamily.map (Laurent.map f) X) = f ∘ scan lo hi X :=
  funext fun _ => Laurent.digit_map ..

variable {lo hi}

variable (p)

private lemma written (x : Band lo hi → R) :
    ∃ X : MatFamily n E (Laurent p R), ∀ a i, (entries X a).digit i =
      if h : lo a ≤ i ∧ i < hi a then x ⟨a, i, h⟩ else 0 := by
  choose y hy using fun a => Laurent.exists_digit (p := p)
    (fun i => if h : lo a ≤ i ∧ i < hi a then x ⟨a, i, h⟩ else 0)
    ⟨lo a, fun i hi => dite_eq_right (fun h => hi.not_ge h.1)⟩
  exact ⟨entries.symm y, hy⟩

def writeBand (x : Band lo hi → R) : MatFamily n E (Laurent p R) :=
  (written p x).choose

lemma writeBand_spec (x : Band lo hi → R) (a i) :
    (entries (writeBand p x) a).digit i =
      if h : lo a ≤ i ∧ i < hi a then x ⟨a, i, h⟩ else 0 :=
  (written p x).choose_spec ..

lemma writeBand_mem (x : Band lo hi → R) : writeBand p x ∈ box lo :=
  fun a i hi => by rw [writeBand_spec, dite_eq_right (fun h => hi.not_ge h.1)]

@[simp] lemma scan_writeBand (x : Band lo hi → R) :
    scan lo hi (writeBand p x) = x := by
  funext ⟨a,i⟩
  exact (writeBand_spec ..).trans (dite_eq_left i.property)

lemma writeBand_map (x : Band lo hi → R) (f : R →+* S) :
    writeBand p (f ∘ x) = MatFamily.map (Laurent.map f) (writeBand p x) := by
  apply entries.injective
  funext a
  change _ = Laurent.map f (entries (writeBand p x) a)
  apply Laurent.ext_digit
  intro i
  rw [writeBand_spec, Laurent.digit_map, writeBand_spec]
  split
  · rfl
  · exact (map_zero f).symm


variable {p}

@[expose] def rectangle (H : Gauge n E (Laurent p R)) (lo : Entries n E → ℤ) :
    AddSubgroup (MatFamily n E (Laurent p R)) :=
  (box lo).comap (ad H).symm.toAddMonoidHom

lemma rect_fil {X : MatFamily n E (Laurent p R)} {H : Gauge n E (Laurent p R)}
    (h : X ∈ rectangle H lo) {d z : ℤ} (hb : H.Bounded d)
    (hl : ∀ a, z+2*d ≤ lo a) : X.Fil z := by
  change (ad H).symm X ∈ box lo at h
  have h₁ := box_const.mp (box_mono (lo := fun _ => z+2*d) hl h)
  rw [← (ad H).apply_symm_apply X]
  exact ((hb.1.mul h₁).mul hb.2).weaken (by omega)

lemma mem_rect {X : MatFamily n E (Laurent p R)} {H : Gauge n E (Laurent p R)}
    {d z : ℤ} (hb : H.Bounded d) (hl : ∀ a, lo a ≤ z-2*d)
    (h : X.Fil z) : X ∈ rectangle H lo :=
  box_mono (hi := fun _ => z-2*d) hl (box_const.mpr
    (((hb.2.mul h).mul hb.1).weaken (by omega)))

lemma rect_mono {H : Gauge n E (Laurent p R)} (le : lo ≤ hi) :
    rectangle H hi ≤ rectangle H lo :=
  fun x h => box_mono le (show (ad H).symm x ∈ box hi from h)


variable [Fintype E] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
    {σ : Equiv.Perm E} {C : Gauge n E (Laurent p k)}

lemma Estimates.rectangles {D : ℤ} (h : Estimates σ C D)
    {q : Slopes n E} (hq : HasSlopes σ C q)
    {z m : ℤ} (hle : z + 6 * D ≤ m) :
    ∃ (H : Gauge n E (Laurent p k)) (d t : Entries n E → ℤ),
      t ≤ d ∧
      (∀ X ∈ rectangle H t, X.Fil z) ∧
      (∀ X : MatFamily n E (Laurent p k), X.Fil m → X ∈ rectangle H d) ∧
      (Nat.card (Band t d) : ℚ) = gap q ∧
      L σ C '' (rectangle H d : Set _) = rectangle H t := by
  obtain ⟨H, d, t, hb, ht, eq, image⟩ := h.image hq
  refine ⟨H, fun a => d a + (z + 3*D), fun a => t a + (z + 3*D),
    fun a => add_le_add_left (ht a).2.1 _, ?_, ?_, ?_, image _⟩
  · exact fun X hX => rect_fil hX hb fun a => by have := ht a; omega
  · exact fun X hX => mem_rect hb (fun a => by have := ht a; omega) hX
  · rw [card_band, Nat.cast_sum, ← eq]
    apply Finset.sum_congr rfl
    intro a _
    rw [add_sub_add_right_eq_sub, ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (ht a).2.1), Int.cast_sub]

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits
