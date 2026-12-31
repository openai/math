module

public import OAI.NumberTheory.Langlands.LatticeModifications.Graded.Hom
public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyGrade

/-!
# Grading book morphisms
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {N : Ac.{0}} [Tensor N] {α : Type} [DecidableEq α]

namespace Book.Valid

variable {F : Finset α} {b b' : Book N α}
variable (h : b.Valid F) (k : b'.Valid F)

include h in
public theorem grade_obj {A} (ha : A ⊆ F) : (b.grade F).v (deg A) = b.v A :=
  (grade_spec h).2.obj ha

include h in
public theorem grade_unit : ArrowEq (b.grade F).unit.hom b.unit :=
  by
    refine ArrowEq.trans ?_ (grade_spec h).2.unit
    apply ArrowEq.symm
    dsimp [Graded.book]
    exact castArrow_arrowEq ..

include h in
public theorem grade_mul {A B C} (p : CatWords A B C) (q : C ⊆ F) :
    ArrowEq ((b.grade F).mul p.add) (b.mul A B C) := by
  have := (grade_spec h).2.mul p q
  simpa only [Graded.book, dite_eq_left p.add] using this

variable (f : (A : Finset α) → Mor (b.v A) (b'.v A))

public def gradeArrow (g) : Mor ((b.grade F).v g) ((b'.grade F).v g) :=
  open Classical in
  if r : IsDeg F g then
    let z := r.choose_spec
    castArrow ((h.grade_obj z.1).symm.trans (congrArg _ z.2))
      ((k.grade_obj z.1).symm.trans (congrArg _ z.2))
      (f r.choose)
  else 0

public theorem gradeArrow_deg {A} (ha : A ⊆ F) :
    ArrowEq (h.gradeArrow k f (deg A)) (f A) := by
  have r : IsDeg F (deg A) := ⟨_,ha,rfl⟩
  rw [gradeArrow, dite_eq_left r]
  refine (castArrow_arrowEq ..).trans ?_
  have t {B} (e : B = A) : ArrowEq (f B) (f A) := by cases e; exact .rfl
  exact t (deg_injective r.choose_spec.2)

public theorem gradeArrow_zero :
    ArrowEq (h.gradeArrow k f 0) (f ∅) := by
  rw [← deg_empty]
  exact h.gradeArrow_deg k f (Finset.empty_subset _)

omit [Tensor N] in
private theorem uniq {X Y : N} (hx : IsZeroA X) (a b : Mor X Y) : a = b :=
  (hx.eq_from a).trans (hx.eq_from b).symm

@[expose] public def gradeHom
    (unit : b.unit ≫ₐ f ∅ = b'.unit)
    (mul : ∀ {A B C}, CatWords A B C → C ⊆ F →
      b.mul A B C ≫ₐ f C = f A ⊗ₐ f B ≫ₐ b'.mul A B C) :
    (b.grade F).Hom (b'.grade F) where
  app := h.gradeArrow k f
  unit :=
    ((h.grade_unit.seq (h.gradeArrow_zero ..)).trans ((ArrowEq.ofEq unit).trans k.grade_unit.symm)).eq
  mul {x y z} e := by
    by_cases hx : IsDeg F x
    case neg => exact uniq ((tRight _).map_isZero ((grade_spec h).1 x hx)) _ _
    by_cases hy : IsDeg F y
    case neg => exact uniq ((tLeft _).map_isZero ((grade_spec h).1 y hy)) _ _
    by_cases hz : IsDeg F z
    case neg =>
      have z0 := (grade_spec k).1 z hz
      exact (z0.eq_to _).trans (z0.eq_to _).symm

    obtain ⟨A,ha,rfl⟩ := hx
    obtain ⟨B,hb,rfl⟩ := hy
    obtain ⟨C,hc,rfl⟩ := hz
    have p := deg_cat e
    have L := (h.grade_mul p hc).seq (h.gradeArrow_deg k f hc)
    have R := ((h.gradeArrow_deg k f ha).tensor (h.gradeArrow_deg k f hb)).seq
      (k.grade_mul p hc)
    exact (L.trans ((ArrowEq.ofEq (mul p hc)).trans R.symm)).eq

public theorem gradeArrow_retract (r : (A : Finset α) → Mor (b'.v A) (b.v A))
    (e : ∀ A, A ⊆ F → f A ≫ₐ r A = aid _) (x) :
    h.gradeArrow k f x ≫ₐ k.gradeArrow h r x = aid _ := by
  by_cases hx : IsDeg F x
  case neg => exact uniq ((grade_spec h).1 x hx) _ _
  obtain ⟨A,ha,rfl⟩ := hx
  have I {X Y : N} (p : X = Y) : ArrowEq (aid X) (aid Y) := by cases p; exact .rfl
  exact (((h.gradeArrow_deg k f ha).seq (k.gradeArrow_deg h r ha)).trans
    ((ArrowEq.ofEq (e A ha)).trans (I (h.grade_obj ha).symm))).eq

end Book.Valid

end OAI.NumberTheory.Langlands.LatticeModifications
