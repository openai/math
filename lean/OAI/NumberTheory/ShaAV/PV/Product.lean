module
public import OAI.NumberTheory.ShaAV.PV.Coord

/-! # Segre product -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV.PV

open MvPolynomial hiding X

variable (X Y : PV)

abbrev segre (z : X × Y) : Lex (X.ι × Y.ι) → ℂ :=
  fun i => X.coord z.1 (ofLex i).1 * Y.coord z.2 (ofLex i).2

theorem segre_top (z : X × Y) :
    X.segre Y z (toLex (X.lead z.1, Y.lead z.2)) = 1 ∧
    ∀ j < toLex (X.lead z.1, Y.lead z.2), X.segre Y z j = 0 := by
  refine ⟨by simp [segre], fun j h => ?_⟩
  rcases (Prod.Lex.toLex_lt_toLex (x := ofLex j)).mp h with h | h
  · exact mul_eq_zero_of_left (X.coord_before z.1 h) _
  · exact mul_eq_zero_of_right _ (Y.coord_before z.2 h.2)

theorem segre_inj : Function.Injective (X.segre Y) := by
  intro z w h
  have hz := X.segre_top Y z
  rw [h] at hz
  have hi := toLex.injective (Normalized.unique hz (X.segre_top Y w))
  obtain ⟨h1,h2⟩ := Prod.mk.inj hi
  refine Prod.ext (X.coord_injective (funext fun i => ?_)) (Y.coord_injective (funext fun j => ?_))
  · have e : Y.coord w.2 (Y.lead z.2) = 1 := h2 ▸ Y.coord_lead _
    simpa [segre,e] using congrFun h (toLex (i, Y.lead z.2))
  · have e : X.coord w.1 (X.lead z.1) = 1 := h1 ▸ X.coord_lead _
    simpa [segre,e] using congrFun h (toLex (X.lead z.1, j))


theorem segre_cut {u : Lex (X.ι × Y.ι) → ℂ} (h : Normalized u)
    (k : ∀ (d : ℕ) (P : MvPolynomial _ ℂ), P.IsHomogeneous d →
      (∀ z, P.eval (X.segre Y z) = 0) → P.eval u = 0) :
    ∃ z, X.segre Y z = u := by
  obtain ⟨ij,e,l⟩ := h
  let i := (ofLex ij).1
  let j := (ofLex ij).2
  let a (s : X.ι) := toLex (s,j)
  let b (t : Y.ι) := toLex (i,t)
  obtain ⟨x,hx⟩ : ∃ x, X.coord x = u ∘ a := by
    apply X.cut ⟨i,e,fun s h => l (a s)
      ((Prod.Lex.toLex_lt_toLex (y := (i,j))).mpr (.inl h))⟩
    intro d P hP vanish
    change P.eval (u ∘ a) = 0
    rw [← eval_rename]
    refine k d _ hP.rename_isHomogeneous fun z => ?_
    have e' : X.segre Y z ∘ a = Y.coord z.2 j • X.coord z.1 := funext fun _ => mul_comm _ _
    rw [eval_rename, e', hP.eval_smul, vanish, mul_zero]
  obtain ⟨y,hy⟩ : ∃ y, Y.coord y = u ∘ b := by
    apply Y.cut ⟨j,e,fun t h => l (b t)
      ((Prod.Lex.toLex_lt_toLex (y := (i,j))).mpr (.inr ⟨rfl,h⟩))⟩
    intro d P hP vanish
    change P.eval (u ∘ b) = 0
    rw [← eval_rename]
    refine k d _ hP.rename_isHomogeneous fun z => ?_
    have e' : X.segre Y z ∘ b = X.coord z.1 i • Y.coord z.2 := rfl
    rw [eval_rename, e', hP.eval_smul, vanish, mul_zero]
  refine ⟨(x,y), funext fun c => ?_⟩
  change X.coord x _ * Y.coord y _ = _
  rw [hx,hy]
  have hc := k _ _
    (((isHomogeneous_X ℂ (a (ofLex c).1)).mul (isHomogeneous_X ℂ (b (ofLex c).2))).sub
      ((isHomogeneous_X ℂ c).mul (isHomogeneous_X ℂ ij))) (by
      intro z
      simp only [map_sub, map_mul, eval_X, sub_eq_zero]
      exact swap _ _ _ _)
  simpa [e, sub_eq_zero] using hc
where
  swap (a b c d : ℂ) : a * b * (c * d) = a * d * (c * b) := by ac_rfl

/-- Segre product. -/
abbrev prod : PV where
  pts := X × Y
  ι := Lex (X.ι × Y.ι)
  coord := X.segre Y
  coord_injective := X.segre_inj Y
  normalized z := ⟨_, X.segre_top Y z⟩
  cut := X.segre_cut Y

theorem prod_coord (z : X × Y) (i : X.ι) (j : Y.ι) :
    (X.prod Y).coord z (toLex (i,j)) = X.coord z.1 i * Y.coord z.2 j := rfl

theorem prod_lead (z : X × Y) :
    (X.prod Y).lead z = toLex (X.lead z.1, Y.lead z.2) :=
  Normalized.unique ((X.prod Y).normalized z).choose_spec (X.segre_top Y z)
