module

public import OAI.NumberTheory.Langlands.Probe.Split
public import OAI.NumberTheory.Langlands.Probe.Single

/-!
# Koszul cube exactness after appropriate line Hom
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe
open CategoryTheory

namespace Reset

variable {n : ℕ}

def vertex (i : Fin n) (b : Bool) (s : Fin n → Bool) : Fin n → Bool :=
  fun j => if j = i then b else s j

def functor (b : Bool) (i : Fin n) : (Fin n → Bool) ⥤ (Fin n → Bool) where
  obj := vertex i b
  map f j := homOfLE (by
    unfold vertex
    split
    · exact le_rfl
    · exact (f j).le)

def front (i : Fin n) : functor false i ⟶ 𝟭 _ where
  app s j := homOfLE (by
    change vertex _ _ _ _ ≤ s j
    unfold vertex
    split <;> simp)

def back (i : Fin n) : 𝟭 _ ⟶ functor true i where
  app s j := homOfLE (by
    change s j ≤ vertex _ _ _ _
    unfold vertex
    split <;> simp)

end Reset

namespace KoszulSplit
open Line Koszul

variable {d : ℕ}
abbrev V (d : ℕ) := Fin (d+1) → Bool
abbrev E (d : ℕ) := Fin (d+1) → ℤ

abbrev wt (s : V d) : E d := weight (one d) () 1 s

theorem wt_le (s : V d) : wt s ≤ 1 := by intro i; simp [wt, weight]; split <;> simp
theorem wt_nonneg (s : V d) : 0 ≤ wt s := by intro i; simp [wt, weight]; split <;> simp

abbrev lev (x : Unit → ℤ) (s : V d) := Koszul.level (one d) x () 1 s

theorem lev_eq (x : Unit → ℤ) (s : V d) :
    lev x s () = x () + ∑ i, wt s i := by simp [lev, Koszul.level, wt]

def slot (p : E d) : Fin (d+1) :=
  if h : ∃ i, 0 < p i then h.choose else 0

theorem slot_pos {p : E d} (h : 0 < ∑ i, p i) : 0 < p (slot p) := by
  have e : ∃ i, 0 < p i := by
    by_contra! ne
    exact h.not_ge (Finset.sum_nonpos fun i _ => ne i)
  rw [slot, dite_eq_left e]
  exact e.choose_spec

def tag (w : E d) {x y : Unit → ℤ} (m : Monom (one d) x y) : E d :=
  m.pow () + w

theorem tag_inj (w : E d) {x y : Unit → ℤ} :
    Function.Injective (tag w (x := x) (y := y)) := by
  intro m m' h
  exact Monom.ext (funext fun () => add_right_cancel h)

theorem reset {x y x' y' : Unit → ℤ} {extent : ℤ}
    (hext : 0 < extent)
    (w w' : E d) (hw : y () - x () + ∑ j, w j = extent)
    (hw' : y' () - x' () + ∑ j, w' j = extent)
    (hsmall : w' ≤ 1)
    (m : Monom (one d) x y)
    (hag : ∀ j, j ≠ slot (tag w m) → w' j = w j) :
    ∃ m' : Monom (one d) x' y', tag w' m' = tag w m := by
  have sum : ∑ j, tag w m j = extent := by
    simp only [tag, Pi.add_apply, Finset.sum_add_distrib]
    rw [m.degree]
    exact hw
  refine ⟨⟨fun _ => tag w m - w', ?_, ?_⟩, sub_add_cancel _ _⟩
  · rintro ⟨⟩ j
    change 0 ≤ tag w m j - w' j
    apply sub_nonneg.mpr
    obtain rfl | hj := eq_or_ne j (slot (tag w m))
    · exact (hsmall _).trans (Int.add_one_le_of_lt (slot_pos (by rw [sum]; exact hext)))
    · rw [hag _ hj]
      exact le_add_of_nonneg_left (m.nonneg () j)
  · rintro ⟨⟩
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    rw [sum, ← hw', add_sub_cancel_right]

variable (d) (x b : Unit → ℤ)

abbrev K := koszul (one d) x () zero_le_one
abbrev outFun : Line ℤ (one d) ⥤ ModuleCat ℚ :=
  (linearCoyoneda ℚ _).obj (.op (bundle _ b))
abbrev inFun : Line ℤ (one d) ⥤ (ModuleCat ℚ)ᵒᵖ :=
  ((linearYoneda ℚ _).obj (bundle _ b)).rightOp

theorem extent_out (s : V d) :
    lev x s () - b () + ∑ j, (1 - wt s) j = x () + (d + 1 : ℤ) - b () := by
  simp [lev_eq, Finset.sum_sub_distrib]
  omega

theorem extent_in (s : V d) :
    b () - lev x s () + ∑ j, wt s j = b () - x () := by rw [lev_eq]; omega

private theorem comp_pow {x y z : Unit → ℤ} (m : Monom (one d) x y) (n : Monom (one d) y z) :
    (m.comp n).pow () = m.pow () + n.pow () := rfl

private theorem wt_reset (s : V d) {i j} (b : Bool) (h : j ≠ i) :
    wt (Reset.vertex i b s) j = wt s j := by
  change (if (if j = i then b else s j) then 1 else 0 : ℤ) = (if s j then 1 else 0)
  simp [h]

/-- The unit cube, viewed under Hom from a line strictly before
the final vertex, splits through cubes degenerating an axis. -/
theorem split_out (h : b () < x () + (d + 1 : ℤ)) :
    Split (Reset.functor false) (K d x ⋙ outFun d b) := by
  refine Split.of_basis Reset.front
    (fun s => Monom (one d) b (lev x s)) (fun s => coeff)
    (fun s => tag (1 - wt s)) (fun _ => tag_inj _) ?_ slot ?_
  · intro s t f m
    refine ⟨m.comp (edge _ _ _ zero_le_one (fun j => (f j).le)), ?_, (Monom.edge_comp _ _).symm⟩
    rw [tag, tag, comp_pow, edge_pow_here, add_assoc]
    congr 1
    change wt t - wt s + (1 - wt t) = _
    rw [add_comm, sub_add_sub_cancel]
  · rintro s m _ rfl
    refine reset (sub_pos.mpr h) _ _ (extent_out ..) (extent_out ..)
      (fun j => sub_le_self _ (wt_nonneg _ j)) _ ?_
    intro j hj
    exact congrArg ((1 : ℤ) - ·) (wt_reset d s false hj)

/-- Dually viewed under Hom into a line strictly after the initial vertex. -/
theorem split_in (h : x () < b ()) :
    Split (Reset.functor true) (K d x ⋙ inFun d b) := by
  refine Split.of_leftOp (Split.of_basis (fun i => NatTrans.op (Reset.back i))
    (fun s => Monom (one d) (lev x s.unop) b) (fun s => coeff)
    (fun s => tag (wt s.unop)) (fun _ => tag_inj _) ?_ slot ?_)
  · intro s t f m
    refine ⟨(edge _ _ _ zero_le_one (fun j => (f.unop j).le)).comp m, ?_, (Monom.edge_comp _ _).symm⟩
    rw [tag, tag, comp_pow, edge_pow_here, add_comm _ (m.pow ()), add_assoc]
    change _ + (wt s.unop - wt t.unop + wt t.unop) = _
    rw [sub_add_cancel]
  · rintro s m _ rfl
    refine reset (sub_pos.mpr h) _ _ (extent_in ..) (extent_in ..) (wt_le _) _ ?_
    intro j hj
    exact wt_reset d s.unop true hj

end KoszulSplit
end OAI.NumberTheory.Langlands.Probe
