module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Pre
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Incline.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.Loan
public import OAI.NumberTheory.Langlands.Cube.Total
public import OAI.NumberTheory.Langlands.Cube.Geometry
public import OAI.NumberTheory.Langlands.QFree
public import OAI.NumberTheory.Langlands.DG.StableDiag
public import Mathlib.Algebra.Order.Field.Rat
import OAI.NumberTheory.Langlands.Cube.Excision
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The jump

A diagram has an expense profile: move each cell along a marked incline
by the specified amount. A sufficiently large jump in the profile makes
its initial part available as a loan against the marked axis.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Incline.Roll
open _root_.CategoryTheory DG

variable {A : Type} [Category.{0} A] [Preadditive A] [Linear ℚ A]
  [MoritaLaw]
  {C : DGCat.{0}} [Stable C]
  {R : Incline C} {l : A → ℤ} {F : Enh (cpx A) C}

/-- A jump of size d at a separating cut (t,t+d). -/
lemma loan (r : R.Roll l F)
    {m : Mark C} {d} (v : R.After m d)
    (p : Profile) (t : ℚ) {T X Y : (cpx A).Obj} {f : T ⟶ X} {g : X ⟶ Y}
    (h : (cpx A).triCat.tri f g)
    (lo : ∀ i, p (l (X.cell i)) ≤ t)
    (hi : ∀ i, t+d ≤ p (l (Y.cell i))) :
    m.Loan ((r.diag p).ob T) ((r.diag p).ob X) := by
  have d0 := v.choose
  have pb : p ≤ bump p d := fun _ => le_add_of_nonneg_right d0
  let q : Profile := ⟨fun i => max (p i) (min (bump p d i) (t+d)),
    fun _ _ h => max_le_max (p.monotone h) (min_le_min ((bump p d).monotone h) le_rfl)⟩

  have pq : p ≤ q := fun _ => le_max_left _ _
  have qb : q ≤ bump p d := fun i => max_le (pb i) (min_le_left _ _)
  have := r.isIso_at qb X (fun i => by
    change max (p _) (min (p _ + d) (t+d)) = _
    rw [min_eq_left (add_le_add_left (lo i) d)]
    exact max_eq_right (pb _))
  have := r.isIso_at pq Y (fun i =>
    (max_eq_left (le_trans (min_le_right _ _) (hi i))).symm)
  obtain ⟨u,e⟩ := r.after v p pb
  let s := atV u.hom X ≫ inv (atV (r.advance qb) X)
  have step : m.arrow ((r.diag p).ob X) ≫ s = atV (r.advance pq) X := by
    dsimp only [s]
    rw [← Category.assoc, ← m.atV_on (r.diag p), ← atV_comp, e,
      ← r.trans pq qb, atV_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine ⟨(r.diag p).h.map f, _, s ≫ (r.diag q).h.map g ≫ inv (atV (r.advance pq) Y), ?_⟩
  have sq : (r.diag p).h.map g ≫ atV (r.advance pq) Y =
      atV (r.advance pq) X ≫ (r.diag q).h.map g := (natH (r.advance pq)).naturality g
  rw [← Category.assoc,step,← Category.assoc,← sq,
    Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  exact (r.diag p).exact h
end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Incline.Roll


namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
open _root_.CategoryTheory DG

private lemma aligned_target {C : Type} [Category.{0} C] {x y z : C} {f : x ⟶ y} {g : x ⟶ z}
    (h : Aligned f g) : ∃ i : y ≅ z, f ≫ i.hom = g := by
  cases h
  exact ⟨.refl _, Category.comp_id _⟩

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

-- Nested precomposition categories
set_option backward.isDefEq.lazyProjDelta false in
lemma backs_left {C D E : DGCat.{0}} (m : Mark C) (Y : Enh D E) :
    (m.left D).Backs (m.left E) (Y.post C.bar).h := by
  intro F
  apply aligned_target
  exact (postMap_aligned ..).symm.trans <|
    ((left_full m F).post Y).trans <|
    (postMap_postMap Y F _).symm.trans (left_full m (Y.comp F)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG Cube LatticeModifications.Collapse Limits

/-- The universal shape of a single jump cube. -/
abbrev Die (n : ℕ) := QFree (Vtx n)

namespace Die

variable {n : ℕ}

def weight (n : ℕ) : (cpx (Die n)).Obj :=
  tw.sh (tot QFree.inclusion) (-n)

abbrev vertex (s : Vtx n) := cpx.single (Die n) ⟨s⟩

lemma triangle (n : ℕ) :
    ∃ (B : (cpx (Die n)).Obj), (∀ i, ∃ s ≠ ⊥, B.cell i = QFree.of s) ∧
      (cpx (Die n)).triCat.ext (weight n) (vertex ⊥) B := by
  let X : Vtx n ⥤ Die n := QFree.inclusion
  obtain ⟨B,k,f,c,e⟩ := excision X
  have h : (cpx (Die n)).triCat.ext _ B c.obj := ⟨_,_,c.tri⟩
  refine ⟨B,k,h.rot' ?_⟩
  rw [e, sub_eq_add_neg, add_comm]
  exact (tw.shift (tot X) (-n)).step (tw.shift _ _)


def depth (s : Die n) : ℤ := level s.obj

lemma level_mono {s t : Vtx n} (h : s ≤ t) : level s ≤ level t := by
  refine Finset.sum_le_sum fun i _ => ?_
  have := h i
  cases a : s i <;> cases b : t i <;> simp_all
  exact (by decide : ¬true ≤ false) this

lemma rises (n : ℕ) : Incline.Rises (depth (n := n)) := by
  intro a b f hf
  have : a.obj ≤ b.obj := by
    by_contra h
    apply hf
    change (f : (a.obj ⟶ b.obj) →₀ ℚ) = (0 : (a.obj ⟶ b.obj) →₀ ℚ)
    exact Finsupp.ext fun i => (h (Cube.le i)).elim
  unfold depth
  exact_mod_cast level_mono this

lemma level_zero (n : ℕ) : level (⊥ : Vtx n) = 0 := by simp [level]

lemma level_pos {s : Vtx n} (h : s ≠ ⊥) : 0 < level s := by
  obtain ⟨i,hi⟩ : ∃ i, s i = true := by
    by_contra! hall
    exact h (funext fun i => by simpa using hall i)
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,Finset.mem_univ _, ?_⟩
  simp [hi]


/-- Relax by depth d per edge of the cube. -/
def slope (d : ℚ) (h : 0 ≤ d) : Incline.Profile :=
  ⟨fun i => i*d, fun _ _ e => mul_le_mul_of_nonneg_right (by exact_mod_cast e) h⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma slope_level (d : ℚ) (h : 0 ≤ d) (s : Die n) :
    slope d h (depth s) = level s.obj * d := by
  simp [slope,depth]

lemma slope_bot (d : ℚ) (h : 0 ≤ d) :
    slope d h (depth (⟨⊥⟩ : Die n)) = 0 := by rw [slope_level, level_zero]; simp

lemma slope_pos (d : ℚ) (h : 0 ≤ d) {s : Vtx n} (hs : s ≠ ⊥) :
    d ≤ slope d h (depth ⟨s⟩) := by
  rw [slope_level]
  exact le_mul_of_one_le_left h (by exact_mod_cast (level_pos hs))

lemma slope_nonneg (d : ℚ) (h : 0 ≤ d) (s : Die n) :
    0 ≤ slope d h (depth s) := by
  rw [slope_level]
  exact mul_nonneg (Nat.cast_nonneg _) h

lemma slope_le (d : ℚ) (h : 0 ≤ d) (s : Die n) :
    slope d h (depth s) ≤ n*d := by
  rw [slope_level]
  have : level s.obj ≤ n := Nat.le.intro (level_add_codim s.obj)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) h

end Die

/-- A jump implementing a cube in test functors V → U.
The profile is chosen to zero out its fee component. -/

structure Jump {V : DGCat.{0}} (U : DGCat.{0})
    (G : Gradient V) (d : ℚ) (n : ℕ) where
  h : 0 ≤ d
  F : Enh (cpx (Die n)) (V ⇉ U)
  free : IsZero (F.ob (Die.weight n))
  roll : (G.left U).Roll Die.depth F

namespace Jump

variable [MoritaLaw]
variable {V U : DGCat.{0}} [Stable U]
variable {G : Gradient V} {d : ℚ} {n : ℕ} (j : Jump U G d n)

abbrev flat := j.roll.diag (Die.slope d j.h)
abbrev corner (s : Vtx n) := j.flat.ob (Die.vertex s)
abbrev fiber := j.flat.ob (Die.weight n)

lemma loan {m : Mark V} (v : G.Before m d) : (m.left U).Loan j.fiber (j.corner ⊥) := by
  obtain ⟨B,hB,f,g,r⟩ := Die.triangle n
  refine j.roll.loan (G.left_after U v) _ 0 r (fun i => ?_) (fun i => ?_)
  · exact le_of_eq (Die.slope_bot d j.h)
  · obtain ⟨s,hs,e⟩ := hB i
    rw [e,zero_add]
    exact Die.slope_pos d j.h hs

lemma kill {m : Mark V} (v : G.Before m (n*d)) :
    (m.left U).arrow j.fiber = 0 := by
  exact j.roll.kill (G.left_after U v) _ _ j.free (n*d)
    (fun _ => Die.slope_le ..)
    (fun _ => le_add_of_nonneg_left (Die.slope_nonneg ..))

lemma fiber_zero {m : Mark V} (v : G.Before m (n*d)) (X : V.Obj) :
    j.fiber.h.map (m.arrow X) = 0 := by
  rw [← m.atV_before, ← m.left_arrow, j.kill v]
  exact atV_zero ..


lemma budget {m : Mark V} (v : G.Before m d) {E : DGCat.{0}} [Stable E] (Y : Enh U E) :
    (m.left E).Loan (Y.comp j.fiber) (Y.comp (j.corner ⊥)) :=
  (j.loan v).map (D := V ⇉ E) _ (Y.post _).exact (m.backs_left Y)

end Jump
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
