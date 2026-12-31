module

public import OAI.NumberTheory.Langlands.Price.RCostDef
public import OAI.NumberTheory.Langlands.PriceCost
public import OAI.NumberTheory.Langlands.Price.Display
public import OAI.NumberTheory.Langlands.Price.Rank
public import OAI.NumberTheory.Langlands.Price.Mass

/-!
# Reading ranks through cones and rank costs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Limits

variable {C : TriCat.{0}} (P : Price C) (p : ℝ)
variable {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- Rank subadditivity across a middle triangle. -/
lemma rk_five (t : C.tri f g) {U V : C} (a : U ⟶ Y) (b : Y ⟶ V) :
    P.rk p (a ≫ b) ≤ P.rk p (f ≫ b) + P.rk p (a ≫ g) := by
  obtain ⟨W,u,s⟩ := C.cone (f ≫ b)
  obtain ⟨i,e⟩ := t.desc (k := b ≫ u) (by rw [← Category.assoc, s.comp])
  have h := P.rk_le_comp_add p (a ≫ b) u
  rw [Category.assoc, ← e, ← Category.assoc] at h
  linarith [P.rk_add p s, P.rk_comp_le_left p (a ≫ g) i]

lemma rk_comp_iso (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso g] :
    P.rk p (f ≫ g) = P.rk p f := by
  refine (P.rk_comp_le_left ..).antisymm ?_
  simpa using P.rk_comp_le_left p (f ≫ g) (inv g)

lemma rk_iso_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso f] :
    P.rk p (f ≫ g) = P.rk p g := by
  refine (P.rk_comp_le_right ..).antisymm ?_
  simpa using P.rk_comp_le_right p (inv f) (f ≫ g)

lemma rk_iso (f : X ⟶ Y) [IsIso f] : P.rk p f = P.r p X := by
  simpa using P.rk_comp_iso p (𝟙 _) f

lemma rk_square {X' Y' : C} {f' : X' ⟶ Y'}
    {u : X ⟶ X'} {v : Y ⟶ Y'} [IsIso u] [IsIso v] (h : f ≫ v = u ≫ f') :
    P.rk p f' = P.rk p f := by
  rw [← P.rk_comp_iso p f v, h, P.rk_iso_comp]

lemma rcost_nonneg (f : X ⟶ Y) : 0 ≤ P.rcost p f := P.r_nonneg ..

lemma rcost_le_cost (f : X ⟶ Y) : P.rcost p f ≤ P.cost f := P.r_le_mass ..

lemma rcost_eq (t : C.tri f g) : P.rcost p f = P.r p Z :=
  P.r_iso p ((C.coneObj_tri f).choose_spec.cone_iso t).choose

lemma rcost_eq' (t : C.tri f g) : P.rcost p g = P.r (p-1) X := by
  obtain ⟨_,s⟩ := C.exists_susp X
  obtain ⟨_,r⟩ := t.rot s
  rw [P.rcost_eq p r, ← P.r_susp s, sub_add_cancel]

lemma rcost_iso (f : X ⟶ Y) [IsIso f] : P.rcost p f = 0 :=
  le_antisymm ((P.rcost_le_cost ..).trans_eq (P.cost_isIso f)) (P.rcost_nonneg ..)

@[simp] lemma rcost_id (X : C) : P.rcost p (𝟙 X) = 0 := P.rcost_iso ..

lemma rcost_comp_le (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.rcost p (f ≫ g) ≤ P.rcost p f + P.rcost p g :=
  P.r_triangle p (C.coneObj_oct f g)

lemma rcost_left_le (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.rcost p f ≤ P.rcost p (f ≫ g) + P.rcost (p+1) g :=
  P.r_triangle_left p (C.coneObj_oct f g)

lemma rcost_right_le (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.rcost p g ≤ P.rcost (p-1) f + P.rcost p (f ≫ g) :=
  P.r_triangle_right p (C.coneObj_oct f g)

/-- Cost is the sum of target deficiency here and source deficiency one floor back. -/
lemma rcost_rk (f : X ⟶ Y) :
    P.rcost p f = P.r p Y - P.rk p f + (P.r (p-1) X - P.rk (p-1) f) := by
  obtain ⟨_,_,t⟩ := C.cone f
  rw [P.rcost_eq _ t, P.r_eq, P.r_eq, P.r_eq, P.rk_cone _ t, P.rk_cone _ t, sub_add_cancel]
  ring

lemma rk_source_defect (f : X ⟶ Y) :
    P.r p X - P.rk p f ≤ P.rcost (p+1) f := by
  rw [P.rcost_rk, add_sub_cancel_right]
  exact le_add_of_nonneg_left (sub_nonneg.mpr (P.rk_le_target ..))

lemma rk_target_defect (f : X ⟶ Y) :
    P.r p Y - P.rk p f ≤ P.rcost p f := by
  rw [P.rcost_rk]; exact le_add_of_nonneg_right (sub_nonneg.mpr (P.rk_le_source ..))

lemma rcost_comp_iso (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso g] :
    P.rcost p (f ≫ g) = P.rcost p f := by
  rw [P.rcost_rk, P.rcost_rk, P.rk_comp_iso, P.rk_comp_iso, P.r_iso p (asIso g)]

lemma rcost_iso_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso f] :
    P.rcost p (f ≫ g) = P.rcost p g := by
  rw [P.rcost_rk, P.rcost_rk, P.rk_iso_comp, P.rk_iso_comp, P.r_iso _ (asIso f)]

lemma rcost_square {X' Y' : C} {f' : X' ⟶ Y'}
    {u : X ⟶ X'} {v : Y ⟶ Y'} [IsIso u] [IsIso v] (h : f ≫ v = u ≫ f') :
    P.rcost p f' = P.rcost p f := by
  rw [← P.rcost_comp_iso p f v, h, P.rcost_iso_comp]

open scoped ZeroObject

lemma isZero_iff_r : IsZero X ↔ ∀ p, P.r p X = 0 := by
  have z (p : ℝ) {Y : C} (h : IsZero Y) := P.r_low (P.low_zero p h)
  refine ⟨fun h p => z p h, fun h => P.mass_eq_zero_iff.mp ?_⟩
  rw [← P.mass_of_isZero (isZero_zero C)]
  exact P.mass_eq_of_r_eq fun p => (h p).trans (z p (isZero_zero C)).symm

lemma isIso_iff_rcost : IsIso f ↔ ∀ p, P.rcost p f = 0 :=
  (C.coneObj_tri f).choose_spec.iso₁_iff.trans P.isZero_iff_r

variable {B : TriCat.{0}} {P} {Q : Price B} {F : C ⥤ B}

lemma Display.rcost (h : P.Display Q F) (p : ℝ) (f : X ⟶ Y) :
    Q.rcost p (F.map f) = P.rcost p f := by
  obtain ⟨_,_,t⟩ := C.cone f
  rw [Q.rcost_eq _ (h.exact t), P.rcost_eq _ t, h.r]

lemma Display.rk (h : P.Display Q F) (p : ℝ) (f : X ⟶ Y) :
    Q.rk p (F.map f) = P.rk p f := by
  obtain ⟨_,_,t⟩ := C.cone f
  rw [Q.rk_cone _ (h.exact t), P.rk_cone _ t, h.D, h.D, h.D]

end OAI.NumberTheory.Langlands.Price
