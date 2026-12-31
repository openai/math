module

public import OAI.NumberTheory.Langlands.Price.CompareBasic

/-!
# Displays

Uniqueness, reflection, pullback and comparison via displays.
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Limits

variable {C E : TriCat.{0}} {P P' : Price C} {Q Q' : Price E} {F : C ⥤ E}
  {p d : ℝ} {X : C}

namespace Display

lemma mass (h : P.Display Q F) (X : C) : Q.mass (F.obj X) = P.mass X := by
  apply P.eq_mass (m := fun X => Q.mass (F.obj X)) (fun _ _ _ _ t => Q.mass_split (h.map_isCut t))
  intro p d Y pos width band
  rw [← h.charge]
  constructor
  · exact (Q.cos_mul_mass_le_narrow pos width ⟨h.high band.1, h.low band.2⟩).trans
      (le_of_abs_le (abs_turnRe_le ..))
  · exact Q.norm_Z_le_mass _

lemma isZero_iff (h : P.Display Q F) : IsZero (F.obj X) ↔ IsZero X := by
  rw [← Q.mass_eq_zero_iff, h.mass, P.mass_eq_zero_iff]

lemma high_iff (h : P.Display Q F) : Q.High p (F.obj X) ↔ P.High p X :=
  (h.map_isCut (P.cut p X)).high_iff.trans (h.isZero_iff.trans (P.cut p X).high_iff.symm)

lemma low_iff (h : P.Display Q F) : Q.Low p (F.obj X) ↔ P.Low p X :=
  (h.map_isCut (P.cut p X)).low_iff.trans (h.isZero_iff.trans (P.cut p X).low_iff.symm)

lemma ge_iff (h : P.Display Q F) : Q.Ge p (F.obj X) ↔ P.Ge p X := by
  simp only [Cuts.Ge, h.high_iff]

lemma reflectsIsomorphisms (h : P.Display Q F) : F.ReflectsIsomorphisms where
  reflects {X Y} f i := by
    obtain ⟨Z,g,t⟩ := C.cone f
    rw [t.iso₁_iff, ← h.isZero_iff]
    exact (h.exact t).iso₁_iff.mp i

lemma upper (h : P.Display Q F) (p : ℝ) (X : C) :
    Nonempty (Q.upper p (F.obj X) ≅ F.obj (P.upper p X)) :=
  (h.map_isCut (P.cut p X)).upper

lemma lower (h : P.Display Q F) (p : ℝ) (X : C) :
    Nonempty (Q.lower p (F.obj X) ≅ F.obj (P.lower p X)) :=
  (h.map_isCut (P.cut p X)).lower

lemma piece (h : P.Display Q F) (a b : ℝ) (X : C) :
    Nonempty (Q.piece a b (F.obj X) ≅ F.obj (P.piece a b X)) :=
  ⟨(Q.lower_iso b (h.upper a X).some).some ≪≫ (h.lower _ _).some⟩

lemma D (h : P.Display Q F) (p : ℝ) (X : C) : Q.D p (F.obj X) = P.D p X := by
  rw [Price.D, Q.Z_iso (h.upper _ _).some, h.charge]; rfl

lemma r (h : P.Display Q F) (p : ℝ) (X : C) : Q.r p (F.obj X) = P.r p X := by
  rw [Price.r, Q.Z_iso (h.piece _ _ _).some, h.charge]; rfl

lemma disp (h : P.Display Q F) (k : P'.Display Q' F) (dsp : Q.Disp Q' d) :
    P.Disp P' d :=
  ⟨fun _ _ x => k.high_iff.mp (dsp.high (h.high x)), fun _ _ x => k.low_iff.mp (dsp.low (h.low x))⟩

lemma close (h : P.Display Q F) (k : P'.Display Q' F) (c : Q.Close Q' d) :
    P.Close P' d where
  nonneg := c.nonneg
  disp := h.disp k c.disp
  mass X := by rw [← h.mass, ← k.mass]; exact c.mass _
  error X := by rw [← h.mass, ← h.charge, ← k.charge]; exact c.error _
  mass' X := by rw [← h.mass, ← k.mass]; exact c.mass' _
  error' X := by rw [← k.mass, ← h.charge, ← k.charge]; exact c.error' _

lemma unique (h : P.Display Q F) (k : P'.Display Q F) : P = P' :=
  (h.close k (.refl Q)).eq_zero

end Display

/-- Criterion that a price restricts. -/
structure Restricts (Q : Price E) (F : C ⥤ E) : Prop where
  exact : TriCat.Exact F
  orth ⦃p X Y⦄ : Q.High p (F.obj X) → Q.Low p (F.obj Y) → ∀ f : X ⟶ Y, f = 0
  cut (p : ℝ) (X : C) : ∃ A B, Q.High p (F.obj A) ∧ Q.Low p (F.obj B) ∧ C.ext A X B

lemma Display.restricts (h : P.Display Q F) : Q.Restricts F where
  exact := h.exact
  orth _ _ _ x y := P.orth (h.high_iff.mp x) (h.low_iff.mp y)
  cut p X := ⟨_, _, h.high (P.cut p X).high, h.low (P.cut p X).low, (P.cut p X).ext⟩

lemma Restricts.isZero (h : Q.Restricts F) (z : IsZero (F.obj X)) : IsZero X :=
  (IsZero.iff_id_eq_zero X).mpr (h.orth (Q.high_zero 0 z) (Q.low_zero 0 z) _)

/-- Restricted price. -/
@[expose] def restrict (Q : Price E) (F : C ⥤ E) (h : Q.Restricts F) : Price C where
  High p X := Q.High p (F.obj X)
  Low p X := Q.Low p (F.obj X)
  high_iso x i := Q.high_iso x (F.mapIso i)
  low_iso x i := Q.low_iso x (F.mapIso i)
  high_susp s := Q.high_susp (s.map h.exact)
  low_susp s := Q.low_susp (s.map h.exact)
  orth x := h.orth x
  high_mono := Q.high_mono
  low_mono := Q.low_mono
  exists_cut := h.cut
  bounded X := Q.bounded (F.obj X)
  Z X := Q.Z (F.obj X)
  add t := Q.add (t.map h.exact)
  sector a b x y nz := Q.sector a b x y (mt h.isZero nz)

lemma Restricts.display (h : Q.Restricts F) : (Q.restrict F h).Display Q F :=
  ⟨h.exact, fun _ => rfl, fun _ _ => id, fun _ _ => id⟩

lemma restricts_of_upper (e : TriCat.Exact F) [F.Full] [F.Faithful]
    (u : ∀ p X, F.essImage (Q.upper p (F.obj X))) : Q.Restricts F where
  exact := e
  orth _ _ _ x y f := F.map_injective (by rw [e.map_zero]; exact Q.orth x y _)
  cut p X := by
    obtain ⟨A, ⟨i⟩⟩ := u p X
    have t := (Q.cut p (F.obj X)).of_iso i.symm (Iso.refl _) (Iso.refl _)
    obtain ⟨f,g,h⟩ := t.ext
    obtain ⟨B,c,k⟩ := C.cone (F.preimage f)
    have k' := e k
    rw [F.map_preimage] at k'
    obtain ⟨j,_⟩ := h.cone_iso k'
    exact ⟨A,B,t.high,Q.low_iso t.low j,_,_,k⟩

lemma restricts_equivalence (Q : Price E) (e : TriCat.Exact F) [F.IsEquivalence] :
    Q.Restricts F :=
  restricts_of_upper e (fun _ _ => ⟨_,⟨F.objObjPreimageIso _⟩⟩)

end OAI.NumberTheory.Langlands.Price
