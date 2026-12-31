module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Width
public import OAI.NumberTheory.Langlands.LatticeModifications.EdgeMap

/-! # Signed elementary intervals

Use the same order argument both for down and up y-step, over arbitrary
perfect rings (for building projective towers). The uniqueness argument
off-center only needs perfect fields in our application.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
open AG

variable {D : Type} [PartialOrder D] {a b c : D} {d : Bool}

/-- Ordinary ≤ for true (down), opposite for false (up). -/
def Below (d : Bool) (a b : D) : Prop :=
  bif d then a ≤ b else b ≤ a

def delta (d : Bool) : ℤ := bif d then 1 else -1

lemma Below.trans (h : Below d a b) (g : Below d b c) : Below d a c := by
  cases d
  · exact le_trans g h
  · exact le_trans h g

lemma Below.refl : Below d a a := by cases d <;> exact le_rfl

variable [ShrinkAction D]

lemma Below.scale (h : Below d a b) (i : ℤ) : Below d (shrinkBy i a) (shrinkBy i b) := by
  cases d <;> exact shrinkBy_mono i h

lemma below_shift (i j : ℤ) :
    Below d (shrinkBy (i+j) a) (shrinkBy i b) ↔ Below d (shrinkBy j a) b :=
  ⟨fun h => by simpa [← shrinkBy_add] using h.scale (-i), fun h =>
    shrinkBy_add i j a ▸ h.scale i⟩

variable {p n : ℕ} [Fact p.Prime]
  {A : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p]
  {B : Type} [CommRing B] [ZeroCast B p] [PerfectRing B p]
  {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p]
  {r : ℕ} {H P M N : Lat p n A} {U V : Lat p n K}

def level (d : Bool) (U : Lat p n K) : ℤ :=
  bif d then U.mass else -U.mass

lemma level_delta : level d (shrinkBy (delta d) U) = level d U - n := by
  cases d <;> simp [level, delta, Lat.mass_shrink]; omega

lemma Below.level_le (h : Below d U V) : level d U ≤ level d V := by
  cases d
  · exact neg_le_neg (Lat.mass_mono h)
  · exact Lat.mass_mono h

lemma Below.eq_level (h : Below d U V) (l : level d U = level d V) : U = V := by
  cases d
  · exact (Lat.eq_of_le_mass h (neg_inj.mp l).le).symm
  · exact Lat.eq_of_le_mass h l.ge

section
omit [ZeroCast A p] [PerfectRing A p]

lemma Below.map (h : Below d P H) (φ : A →+* B) : Below d (P.map φ) (H.map φ) := by
  cases d <;> exact Lat.map_mono φ h

/-- Elementary interval, written high to low (in the signed order). -/
def Span (d : Bool) (r : ℕ) (H P : Lat p n A) : Prop :=
  bif d then Lat.Down r H P else Lat.Down r P H

lemma span_flip : Span (!d) r P H ↔ Span d r H P := by cases d <;> rfl

namespace Span

lemma map (h : Span d r H P) (φ : A →+* B) : Span d r (H.map φ) (P.map φ) := by
  cases d <;> exact Lat.Down.map h φ

lemma lo (h : Span d r H P) : Below d P H := by
  cases d <;> exact IsModification.le h

end Span
end

lemma span_zero : Span d 0 H P ↔ H = P := by
  cases d <;> simp [Span, Lat.down_zero, eq_comm]

namespace Span

lemma hi (h : Span d r H P) : Below d (shrinkBy (delta d) H) P := by
  cases d
  · exact (shrinkBy_le_iff ..).mp (Lat.Down.shrink_le h)
  · exact Lat.Down.shrink_le h

lemma diff (h : Span d r U V) : level d U - level d V = r := by
  cases d
  · change -_ - -_ = _
    rw [neg_sub_neg]
    exact Lat.Down.mass h
  · exact Lat.Down.mass h

omit [ZeroCast K p] [PerfectRing K p] in
lemma bound (h : Span d r U V) : r ≤ n := by
  cases d <;> exact Lat.Down.rank_le h

lemma mkField (l : Below d V U) (t : Below d (shrinkBy (delta d) U) V)
    (m : level d U - level d V = r) : Span d r U V := by
  cases d
  · change -_ - -_ = _ at m
    rw [neg_sub_neg] at m
    exact Lat.down_iff.mpr ⟨l, (shrinkBy_le_iff ..).mpr t, m⟩
  · exact Lat.down_iff.mpr ⟨l, t, m⟩

private lemma near (l : Below d P H) (t : Below d (shrinkBy (delta d) H) P) :
    Within 1 H P := by
  cases d
  · exact ⟨le_trans (shrinkBy_one_le H) l, (shrinkBy_le_iff ..).mpr t⟩
  · exact ⟨t, le_trans (shrinkBy_one_le P) l⟩

lemma within (h : Span d r H P) : Within 1 H P := near h.lo h.hi

lemma of_fields (c : Commens H P)
    (h : ∀ {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p] (φ : A →+* K),
      Span d r (H.map φ) (P.map φ)) :
    Span d r H P := by
  cases d
  · exact down_of_field c.symm h
  · exact down_of_field c h

lemma mk (l : Below d P H) (t : Below d (shrinkBy (delta d) H) P)
    (m : ∀ {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p] (φ : A →+* K),
      level d (H.map φ) - level d (P.map φ) = r) : Span d r H P :=
  of_fields (near l t).commens (fun φ =>
    mkField (l.map φ) (by rw [← Lat.map_shrink]; exact t.map φ) (m φ))

lemma scale (h : Span d r H P) (i : ℤ) : Span d r (shrinkBy i H) (shrinkBy i P) := by
  apply mk (h.lo.scale _)
  · rw [← shrinkBy_add, add_comm, below_shift]
    exact h.hi
  · intro _ _ _ _ φ
    rw [Lat.map_shrink, Lat.map_shrink, ← (h.map φ).diff]
    cases d <;> simp [level, Lat.mass_shrink]; omega

lemma rotate (h : Span d r H P) : Span d (n-r) P (shrinkBy (delta d) H) := by
  refine mk h.hi (h.lo.scale _) ?_
  intro _ _ _ _ φ
  rw [Lat.map_shrink, level_delta]
  have := (h.map φ).diff
  have := (h.map φ).bound
  omega

lemma compatible (h : Span d r H P) (m : Span d 1 H M) (t : Span d 1 P N)
    (l : Below d N M) (u : Below d (shrinkBy (delta d) M) N) :
    Span d r M N := by
  refine mk l u ?_
  intro _ _ _ _ φ
  have := (h.map φ).diff
  have := (m.map φ).diff
  have := (t.map φ).diff
  omega

/-- Center condition gives the inner bundle interval. -/
lemma width (h : Span d r H P) (m : Span d 1 H M) (c : Below d P M) :
    Span d (n-r+1) P (shrinkBy (delta d) M) := by
  refine mk ((m.lo.scale _).trans h.hi) (c.scale _) ?_
  intro _ _ _ _ φ
  rw [Lat.map_shrink, level_delta]
  have := (h.map φ).diff
  have := (h.map φ).bound
  have := (m.map φ).diff
  omega

lemma scale_iff (i : ℤ) : Span d r (shrinkBy i H) (shrinkBy i P) ↔ Span d r H P :=
  ⟨fun h => by simpa [← shrinkBy_add] using h.scale (-i), fun h => h.scale _⟩

private lemma meet (U V : Lat p n K) :
    ∃ I S, (∀ Z, Below d Z I ↔ Below d Z U ∧ Below d Z V) ∧
      (∀ Z, Below d S Z ↔ Below d U Z ∧ Below d V Z) ∧
      level d I + level d S = level d U + level d V := by
  cases d
  · refine ⟨U ⊔ V, U ⊓ V, fun _ => sup_le_iff, fun _ => le_inf_iff, ?_⟩
    have := Lat.mass_modular U V
    simp [level]
    omega
  · exact ⟨U ⊓ V, U ⊔ V, fun _ => le_inf_iff, fun _ => sup_le_iff, Lat.mass_modular U V⟩

/-- Away from the center there is a unique compatible choice, on the opposite wing. -/
lemma away {W : Lat p n K} (h : Span d r U V) (m : Span d 1 U W) (c : ¬ Below d V W) :
    ∃ N, Span d 1 V N ∧ Span d r W N ∧ Below d (shrinkBy (delta d) U) N ∧
      (∀ Z, Span d 1 V Z → Span d r W Z → Z = N) := by
  obtain ⟨I, S, hI, hS, e⟩ := meet (d := d) V W
  have ws := ((hS S).mp .refl).2
  have su := (hS U).mpr ⟨h.lo, m.lo⟩
  have ne : level d W ≠ level d S := fun z =>
    c ((hS W).mp (by rw [ws.eq_level z]; exact .refl)).1
  have : level d V - level d I = 1 := by
    have := ws.level_le
    have := su.level_le
    have := m.diff
    omega
  obtain ⟨iv, iw⟩ := (hI _).mp .refl
  have ii := (hI _).mpr ⟨h.hi, m.hi⟩
  have t : Span d 1 V I := mkField iv ((h.lo.scale _).trans ii) this
  refine ⟨I, t, h.compatible m t iw ((m.lo.scale _).trans ii), ii, fun Z hv hw => ?_⟩
  exact ((hI _).mpr ⟨hv.lo, hw.lo⟩).eq_level (by have := hv.diff; omega)

end Span
end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
