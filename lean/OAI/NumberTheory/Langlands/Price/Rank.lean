module

public import OAI.NumberTheory.Langlands.Price.RankDef
import all OAI.NumberTheory.Langlands.Price.RankDef
import OAI.NumberTheory.Langlands.Price.D

/-!
# Rank calculus (arrow ranks in a price)

A rank on every arrow; most lemmas in the first section follow by octahedral
and the triangle inequality for D. This is convenient for working with
images upstairs even if the exact functors don't preserve an entire heart.

Also, factorization through the "image": factoring any arrow so the first
fiber lies above p and the second fiber at most p.
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Limits

variable {C : TriCat.{0}} (P : Price C)
variable {W X Y Z : C}

lemma rk_cone (p : ℝ) {f : X ⟶ Y} {g : Y ⟶ Z} (t : C.tri f g) :
    P.rk p f = P.D p X + P.D (p+1) Y - P.D (p+1) Z := by
  obtain ⟨_, u⟩ := (C.cone f).choose_spec
  unfold rk
  rw [P.D_iso _ (u.cone_iso t).choose]

lemma rk_fiber (p : ℝ) {f : X ⟶ Y} {g : Y ⟶ Z} (t : C.tri f g) :
    P.rk p g = P.D p Y + P.D (p+1) Z - P.D p X := by
  obtain ⟨_, _, u⟩ := C.cone g
  rw [P.rk_cone _ u, P.D_susp (t.susp u)]

lemma rk_nonneg (p : ℝ) (f : X ⟶ Y) : 0 ≤ P.rk p f := by
  obtain ⟨_, _, t⟩ := C.cone f
  obtain ⟨_, s⟩ := C.exists_susp X
  rw [P.rk_cone _ t, ← P.D_susp s, sub_nonneg, add_comm (P.D _ _)]
  exact P.D_triangle _ (t.ext.rot s)

@[simp]
lemma rk_id (p : ℝ) (X : C) : P.rk p (𝟙 X) = P.r p X := by
  rw [P.rk_cone _ (C.id₁ X), P.D_low (P.low_zero _ (isZero_zero _)), sub_zero, P.r_eq]

lemma rk_add (p : ℝ) {f : X ⟶ Y} {g : Y ⟶ Z} (t : C.tri f g) :
    P.rk p f + P.rk p g = P.r p Y := by
  rw [P.rk_cone _ t, P.rk_fiber _ t, P.r_eq]
  ring

lemma rk_le_source (p : ℝ) (f : X ⟶ Y) : P.rk p f ≤ P.r p X := by
  obtain ⟨_, g, t⟩ := C.fiber f
  rw [← P.rk_add p t]
  exact le_add_of_nonneg_left (P.rk_nonneg p g)

lemma rk_le_target (p : ℝ) (f : X ⟶ Y) : P.rk p f ≤ P.r p Y := by
  obtain ⟨_, g, t⟩ := C.cone f
  rw [← P.rk_add p t]
  exact le_add_of_nonneg_right (P.rk_nonneg p g)

lemma rk_comp_of_high {p : ℝ} {f : W ⟶ X} {g : X ⟶ Y} (t : C.tri f g) (h : P.High p W)
    (i : Y ⟶ Z) : P.rk p (g ≫ i) = P.rk p i := by
  obtain ⟨_, _, u⟩ := C.fiber i
  obtain ⟨_, _, v⟩ := C.fiber (g ≫ i)
  rw [P.rk_fiber _ v, P.rk_fiber _ u, P.D_add_high t.ext h, P.D_add_high (t.coct_ext u v) h]
  ring

@[simp]
lemma rk_zero (p : ℝ) : P.rk p (0 : X ⟶ Y) = 0 := by
  obtain ⟨h, l, _, _, t⟩ := P.cut p X
  have k := P.rk_comp_of_high t h (0 : _ ⟶ Y)
  rw [Limits.comp_zero] at k
  rw [k]
  exact ((P.rk_le_source ..).trans_eq (P.r_low l)).antisymm (P.rk_nonneg ..)

lemma rk_le_comp_add (p : ℝ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.rk p f + P.rk p g ≤ P.rk p (f ≫ g) + P.r p Y := by
  obtain ⟨_, _, t⟩ := C.fiber f
  obtain ⟨_, _, u⟩ := C.fiber g
  obtain ⟨_, _, v⟩ := C.fiber (f ≫ g)
  rw [P.rk_fiber _ t, P.rk_fiber _ u, P.rk_fiber _ v, P.r_eq]
  linarith [P.D_triangle p (t.coct_ext u v)]

lemma rk_add_le_of_zero (p : ℝ) {f : X ⟶ Y} {g : Y ⟶ Z} (h : f ≫ g = 0) :
    P.rk p f + P.rk p g ≤ P.r p Y := by
  simpa [h] using P.rk_le_comp_add p f g

lemma rk_comp_le_left (p : ℝ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.rk p (f ≫ g) ≤ P.rk p f := by
  obtain ⟨_, i, t⟩ := C.fiber f
  linarith [P.rk_add_le_of_zero p (show i ≫ f ≫ g = 0 by rw [← Category.assoc, t.comp, zero_comp]),
    P.rk_add p t]

lemma rk_comp_le_right (p : ℝ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.rk p (f ≫ g) ≤ P.rk p g := by
  obtain ⟨_, i, t⟩ := C.cone g
  linarith [P.rk_add_le_of_zero p (show (f ≫ g) ≫ i = 0 by rw [Category.assoc, t.comp, comp_zero]),
    P.rk_add p t]

lemma rk_comp_epi {p : ℝ} {f : X ⟶ Y} (h : P.rk p f = P.r p Y) (g : Y ⟶ Z) :
    P.rk p (f ≫ g) = P.rk p g :=
  (P.rk_comp_le_right ..).antisymm (by linarith [P.rk_le_comp_add p f g])

lemma rk_comp_mono {p : ℝ} {g : Y ⟶ Z} (h : P.rk p g = P.r p Y) (f : X ⟶ Y) :
    P.rk p (f ≫ g) = P.rk p f :=
  (P.rk_comp_le_left ..).antisymm (by linarith [P.rk_le_comp_add p f g])

lemma rk_epi_of_high {p : ℝ} {f : W ⟶ X} {g : X ⟶ Y} (t : C.tri f g) (h : P.High p W) :
    P.rk p g = P.r p Y := by
  simpa using P.rk_comp_of_high t h (𝟙 Y)

lemma rk_mono_of_low {p : ℝ} {f : X ⟶ Y} {g : Y ⟶ Z} (t : C.tri f g) (h : P.Low (p+1) Z) :
    P.rk p f = P.r p X := by
  rw [P.rk_cone _ t, P.D_add_low t.ext h, P.D_low h, sub_zero, P.r_eq]

lemma rk_epi_mono {p : ℝ} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : P.rk p f = P.r p Y) (hg : P.rk p g = P.r p Y) :
    P.rk p (f ≫ g) = P.r p Y :=
  (P.rk_comp_epi hf g).trans hg

/-- Image factorization at floor p. -/
lemma factor (p : ℝ) (f : X ⟶ Y) :
    ∃ (I : C) (q : X ⟶ I) (j : I ⟶ Y), q ≫ j = f ∧
      (∃ (K : C) (u : K ⟶ X), C.tri u q ∧ P.High p K) ∧
      (∃ (Z : C) (v : Y ⟶ Z), C.tri j v ∧ P.Low (p+1) Z) := by
  -- fiber cut, oct.
  obtain ⟨F, i, t⟩ := C.fiber f
  obtain ⟨h, l, a, b, cut⟩ := P.cut p F
  obtain ⟨I, q, v⟩ := C.cone (a ≫ i)
  obtain ⟨_, j, tri, _, eq⟩ := cut.oct t v
  obtain ⟨Z, s⟩ := C.exists_susp (P.lower p F)
  obtain ⟨r, tr⟩ := tri.rot s
  exact ⟨I,q,j,eq,⟨_,_,v,h⟩,⟨Z,r,tr,(P.low_susp s).mpr l⟩⟩

/-- Rank Frobenius inequality. -/
lemma rk_frob (p : ℝ) (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    P.rk p (f ≫ g) + P.rk p (g ≫ h) ≤ P.rk p (f ≫ g ≫ h) + P.rk p g := by
  obtain ⟨I, q, j, rfl, ⟨_, _, t, ht⟩, _, _, v, hv⟩ := P.factor p g
  have epi := P.rk_epi_of_high t ht
  have mono := P.rk_mono_of_low v hv
  rw [P.rk_epi_mono epi mono, ← Category.assoc, P.rk_comp_mono mono, Category.assoc q,
    P.rk_comp_epi epi, ← Category.assoc]
  exact P.rk_le_comp_add p _ _

lemma rk_frob_zero (p : ℝ) {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z} (z : f ≫ g ≫ h = 0) :
    P.rk p (f ≫ g) + P.rk p (g ≫ h) ≤ P.rk p g := by
  simpa [z] using P.rk_frob p f g h

end OAI.NumberTheory.Langlands.Price
