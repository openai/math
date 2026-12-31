module

public import OAI.NumberTheory.Langlands.LatticeModifications.BookMap
public import OAI.NumberTheory.Langlands.LatticeModifications.Raw
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Extending books to graded algebras

`Book.grade F` extending by zero to all degrees. Use the
`Agrees` and support statements when manipulating this.
-/

noncomputable section

open scoped Classical
open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

variable {N : Ac.{0}} [Tensor N] {α : Type} [DecidableEq α]

namespace Graded

@[expose] public def book (r : Graded N (α → ℤ)) : Book N α where
  v A := r.v (deg A)
  unit := castArrow rfl (by rw [deg_empty]) r.unit.hom
  mul A B C :=
    if h : deg A + deg B = deg C then r.mul h else 0

@[expose] public def On (r : Graded N (α → ℤ)) (F : Finset α) : Prop :=
  ∀ x, ¬ IsDeg F x → IsZeroA (r.v x)

/-- Stronger support with literal zero object, for record transport. -/
@[expose] public def Focused (r : Graded N (α → ℤ)) (F : Finset α) : Prop :=
  ∀ x, ¬ IsDeg F x → r.v x = 0

end Graded

private def fallback : Graded N (α → ℤ) where
  v _ := tUnit N
  unit := .refl _
  mul _ := (tLUnit _).hom
  assoc _ _ _ _ := by rw [←Mor.seq_assoc (tAssoc ..).hom, tTriangle, tLUnit_tUnit]
  braid _ _ := by rw [tBraid_tLUnit, tLUnit_tUnit]
  lunit _ := by rw [IsoA.refl_hom, tMap_aid, Mor.aid_seq]
  runit _ := by rw [IsoA.refl_hom, tMap_aid, Mor.aid_seq, tLUnit_tUnit]


namespace Book

omit [Tensor N] in
private theorem eqFrom {X Y : N} (h : IsZeroA X) (a b : Mor X Y) : a = b :=
  (h.eq_from a).trans (h.eq_from b).symm

omit [Tensor N] in
private theorem eqTo {X Y : N} (h : IsZeroA Y) (a b : Mor X Y) : a = b :=
  (h.eq_to a).trans (h.eq_to b).symm

private theorem extend (F : Finset α) (b : Book N α) (h : b.Valid F) :
    ∃ r : Graded N (α → ℤ), r.Focused F ∧ r.On F ∧ Agrees F r.book b := by
  let v := fun x => if h : IsDeg F x then b.v h.choose else 0
  have vz x (p : ¬ IsDeg F x) : IsZeroA (v x) := by
    dsimp [v]; rw [dite_eq_right p]
    exact .zero N
  have ve {A} (p : A ⊆ F) : v (deg A) = b.v A := by
    have h : IsDeg F (deg A) := ⟨_, p, rfl⟩
    dsimp [v]
    rw [dite_eq_left h, deg_injective h.choose_spec.2]
  let unit : Mor (tUnit N) (v 0) := castArrow rfl
    ((ve (Finset.empty_subset F)).symm.trans (congrArg v deg_empty)) b.unit
  have ue : ArrowEq unit b.unit := castArrow_arrowEq ..
  have ui := ue.isIso h.unit_iso
  have mk (x y z) :
      ∃ m : Mor (v x ⊗ₒ v y) (v z), ∀ {A B C}, A ⊆ F → B ⊆ F → C ⊆ F →
        deg A = x → deg B = y → deg C = z → ArrowEq m (b.mul A B C) := by
    by_cases h : IsDeg F x ∧ IsDeg F y ∧ IsDeg F z
    · rcases h with ⟨⟨A,a,rfl⟩,⟨B,c,rfl⟩,⟨C,d,rfl⟩⟩
      refine ⟨castArrow ?_ (ve d).symm (b.mul A B C), ?_⟩
      · rw [ve a, ve c]
      · intro A' B' C' _ _ _ a' b' c'
        rw [deg_injective a', deg_injective b', deg_injective c']
        exact castArrow_arrowEq ..
    · exact ⟨0, fun a b c a' b' c' =>
        (h ⟨⟨_,a,a'⟩,⟨_,b,b'⟩,⟨_,c,c'⟩⟩).elim⟩
  let m := fun x y z => (mk x y z).choose
  have me {A B C} (p : CatWords A B C) (q : C ⊆ F) :
      ArrowEq (m (deg A) (deg B) (deg C)) (b.mul A B C) :=
    (mk ..).choose_spec (p.left.trans q) (p.right.trans q) q rfl rfl rfl
  refine ⟨⟨v, ui.iso, fun {_ _ _} _ => m .., ?assoc, ?braid, ?lunit, ?runit⟩, fun _ p => dite_eq_right p, vz, ?agree⟩
  case agree =>
    constructor
    · exact fun q => ve q
    · exact (castArrow_arrowEq rfl ..).trans ue
    · intro A B C p q
      simp only [Graded.book, dite_eq_left p.add]
      exact me p q
  case assoc =>
    intro x y z s t w a b' c d
    by_cases hw : IsDeg F w
    case neg => exact eqTo (vz w hw) _ _
    by_cases hx : IsDeg F x
    case neg => exact eqFrom ((tRight _).map_isZero ((tRight _).map_isZero (vz x hx))) _ _
    by_cases hy : IsDeg F y
    case neg => exact eqFrom ((tRight _).map_isZero ((tLeft _).map_isZero (vz y hy))) _ _
    by_cases hz : IsDeg F z
    case neg => exact eqFrom ((tLeft _).map_isZero (vz z hz)) _ _
    obtain ⟨H,hh,rfl⟩ := hw
    obtain ⟨A,ha,rfl⟩ := hx
    obtain ⟨B,hb,rfl⟩ := hy
    obtain ⟨C,hc,rfl⟩ := hz
    obtain ⟨p,q⟩ := deg_three (by rw [a]; exact b')
    obtain ⟨r,u⟩ := deg_three (by rw [c]; rw [add_comm]; exact d)
    have : s = deg (A ∪ B) := a.symm.trans p.add
    have : t = deg (B ∪ C) := c.symm.trans r.add
    clear a c b' d
    subst s t
    have lhs := ((me p (q.left.trans hh)).wr (ve hc)).seq (me q hh)
    have rhs := (ArrowEq.assoc (ve ha) (ve hb) (ve hc)).seq
      (((me r (u.left.trans hh)).wl (ve ha)).seq (me u.symm hh))
    exact (lhs.trans ((.ofEq (h.assoc p q r u.symm hh) : ArrowEq _ _).trans rhs.symm)).eq
  case braid =>
    intro x y z a _
    by_cases hz : IsDeg F z
    case neg => exact eqTo (vz z hz) _ _
    by_cases hx : IsDeg F x
    case neg => exact eqFrom ((tRight _).map_isZero (vz x hx)) _ _
    by_cases hy : IsDeg F y
    case neg => exact eqFrom ((tLeft _).map_isZero (vz y hy)) _ _
    obtain ⟨C,hc,rfl⟩ := hz
    obtain ⟨A,ha,rfl⟩ := hx
    obtain ⟨B,hb,rfl⟩ := hy
    have p := deg_cat a
    have lhs := me p hc
    have rhs := (ArrowEq.braid (ve ha) (ve hb)).seq (me p.symm hc)
    exact (lhs.trans ((ArrowEq.ofEq (h.braid p hc)).trans rhs.symm)).eq
  case lunit =>
    intro x
    by_cases hx : IsDeg F x
    case neg => exact eqTo (vz x hx) _ _
    obtain ⟨A,ha,rfl⟩ := hx
    have p := (mk 0 (deg A) (deg A)).choose_spec (Finset.empty_subset _) ha ha deg_empty rfl rfl
    have lhs := (ue.wr (ve ha)).seq p
    have rhs := ArrowEq.lunit (ve ha)
    exact (lhs.trans ((ArrowEq.ofEq (h.lunit ha)).trans rhs.symm)).eq
  case runit =>
    intro x
    by_cases hx : IsDeg F x
    case neg => exact eqTo (vz x hx) _ _
    obtain ⟨A,ha,rfl⟩ := hx
    have p := (mk (deg A) 0 (deg A)).choose_spec ha (Finset.empty_subset _) ha rfl deg_empty rfl
    have lhs := (ue.wl (ve ha)).seq p
    have rhs := ArrowEq.runit (ve ha)
    exact (lhs.trans ((ArrowEq.ofEq (h.runit ha)).trans rhs.symm)).eq

public def grade (b : Book N α) (F : Finset α) : Graded N (α → ℤ) :=
  if h : b.Valid F then (extend F b h).choose else fallback

public theorem grade_spec {b : Book N α} {F : Finset α} (h : b.Valid F) :
    (b.grade F).On F ∧ Agrees F (b.grade F).book b := by
  unfold grade
  rw [dite_eq_left h]
  exact (extend F b h).choose_spec.2

public theorem grade_focused {b : Book N α} {F : Finset α} (h : b.Valid F) :
    (b.grade F).Focused F := by
  unfold grade
  rw [dite_eq_left h]
  exact (extend F b h).choose_spec.1

end Book

end OAI.NumberTheory.Langlands.LatticeModifications
