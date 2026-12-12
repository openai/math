module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Ready
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Jacobian

/-!
# From implicit gates to systems

Compose the simple-root steps of a gate expression into a single
polynomial system with invertible Jacobian along a continuous solution
on the closed cube. In particular these are smooth functions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect

open Set Filter Topology


open PolyImplicit MvPolynomial

variable {n : ℕ}

abbrev Eqns (n m : ℕ) := Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ

/-- A polynomial system and regular solution on the closed cube. -/
structure System (n : ℕ) where
  m : ℕ
  p : Eqns n m
  y : BoxSpace n → BoxSpace m
  cont : ContinuousOn y tile
  sol : ∀ x ∈ tile, Solution p x (y x)

namespace System

def rows (S : System n) : Set (BoxSpace n → ℝ) := range (fun i x => S.y x i)

lemma empty : Nonempty (System n) := by
  refine ⟨0, 0, 0, continuousOn_const, fun _ _ => ⟨fun i => Fin.elim0 i, ?_⟩⟩
  simp [jac]

variable {m : ℕ}

/-- Add one equation. -/
private def more (p : Eqns n m) (q : MvPolynomial (Fin n ⊕ Fin (m+1)) ℚ) :
    Eqns n (m+1) :=
  Fin.cons q (fun i => rename (Sum.map id Fin.succ) (p i))

private def varsAt (x : BoxSpace n) (y : BoxSpace m) (t : ℝ) :
    Fin n ⊕ Fin (m+1) → ℝ :=
  Sum.elim x (Fin.cons t y)

private lemma more_solution {p : Eqns n m} {x : BoxSpace n} {y : BoxSpace m} {t : ℝ}
    (h : Solution p x y) {q : MvPolynomial (Fin n ⊕ Fin (m+1)) ℚ}
    (hq : aeval (varsAt x y t) q = 0)
    (hd : deriv (fun z => aeval (varsAt x y z) q) t ≠ 0) :
    Solution (more p q) x (Fin.cons t y) := by
  let j := Sum.map (@id (Fin n)) (@Fin.succ m)
  let v := varsAt x y t
  have hj : Function.Injective j := Sum.map_injective.mpr
    ⟨Function.injective_id, Fin.succ_injective _⟩
  have hv : v ∘ j = Sum.elim x y := by
    funext i
    cases i <;> simp [v, j, varsAt]
  constructor
  · intro i
    change aeval v _ = 0
    cases i using Fin.cases with
    | zero => exact hq
    | succ i =>
      rw [more, Fin.cons_succ, aeval_rename, hv]
      exact h.1 i
  let A := Matrix.of fun i k => aeval v (pderiv (.inr k) (more p q i))
  have hzero (i : Fin m) : A i.succ 0 = 0 := by
    simp only [A, Matrix.of_apply]
    rw [more, Fin.cons_succ,
      pderiv_eq_zero_of_notMem_vars, map_zero]
    intro hc
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (vars_rename _ _ hc)
    cases z <;> simp at hz
  have hd0 : A 0 0 ≠ 0 := by
    have upd (z : ℝ) : Function.update v (.inr 0) z = varsAt x y z := by
      funext i
      rcases i with i|i
      · simp [v, varsAt]
      · cases i using Fin.cases <;> simp [v, varsAt]
    change aeval v (pderiv (.inr 0) q) ≠ 0
    rw [← (hasDerivAt_aeval_update q v (.inr 0)).deriv]
    simp only [upd]
    exact hd
  have hsub : A.submatrix Fin.succ Fin.succ =
      Matrix.of (fun i k => aeval (Sum.elim x y) (pderiv (.inr k) (p i))) := by
    ext i k
    simp only [Matrix.submatrix_apply, A, Matrix.of_apply, more, Fin.cons_succ]
    rw [show Sum.inr k.succ = j (.inr k) from rfl, pderiv_rename hj, aeval_rename, hv]
  change A.det ≠ 0
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [hzero, hsub, hd0]
  exact h.2

private lemma add_row (S : System n) (f : BoxSpace n → ℝ)
    (hf : ContinuousOn f tile) (q : MvPolynomial (Fin n ⊕ Fin (S.m+1)) ℚ)
    (h : ∀ x ∈ tile, aeval (varsAt x (S.y x) (f x)) q = 0 ∧
      deriv (fun z => aeval (varsAt x (S.y x) z) q) (f x) ≠ 0) :
    ∃ T : System n, S.rows ⊆ T.rows ∧ f ∈ T.rows := by
  let y := fun x => (Fin.cons (f x) (S.y x) : BoxSpace (S.m+1))
  have hc : ContinuousOn y tile := by
    apply continuousOn_pi.mpr
    intro i
    cases i using Fin.cases with
    | zero => exact hf
    | succ i => simpa [y] using continuousOn_pi.mp S.cont i
  refine ⟨⟨_, more S.p q, y, hc,
    fun x hx => more_solution (S.sol x hx) (h x hx).1 (h x hx).2⟩, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨i.succ, funext fun x => by simp [y]⟩
  · exact ⟨(0 : Fin (S.m+1)), rfl⟩

private lemma add_gate {f : BoxSpace n → ℝ} (hf : Gate f) (S : System n) :
    ∃ T : System n, S.rows ⊆ T.rows ∧ f ∈ T.rows := by
  induction hf generalizing S with
  | coord i =>
    apply S.add_row _ (continuous_apply _).continuousOn (X (.inr 0) - X (.inl i))
    intro x hx
    simp [varsAt]
  | @root f ι _ a _ hc P hs ih =>
    classical
    have grow (s : Finset ι) : ∃ T : System n, S.rows ⊆ T.rows ∧
        ∀ i ∈ s, a i ∈ T.rows := by
      induction s using Finset.induction with
      | empty => exact ⟨S, Subset.rfl, by simp⟩
      | @insert i s _ h =>
        obtain ⟨T, hST, hT⟩ := h
        obtain ⟨U, hTU, hi⟩ := ih i T
        refine ⟨U, hST.trans hTU, ?_⟩
        rw [Finset.forall_mem_insert]
        exact ⟨hi, fun j hj => hTU (hT j hj)⟩
    let := Fintype.ofFinite ι
    obtain ⟨T, hST, hT⟩ := grow Finset.univ
    have row (i : ι) : ∃ j, (fun x => T.y x j) = a i := hT i (Finset.mem_univ _)
    choose j hj using row
    let r := fun i : Option ι => (Sum.inr (i.elim 0 (fun k => (j k).succ)) :
      Fin n ⊕ Fin (T.m+1))
    have e (x) (z) :
        varsAt x (T.y x) z ∘ r = fun i => i.elim z (fun k => a k x) := by
      funext i
      cases i with
      | none => rfl
      | some k => simp [r, varsAt, ← hj k]
    obtain ⟨U, hTU, hU⟩ := T.add_row f hc (rename r P) fun x hx => by
      simp only [aeval_rename, e]
      exact hs x hx
    exact ⟨U, hST.trans hTU, hU⟩

end System

open scoped ContDiff

variable {f : BoxSpace n → ℝ}

lemma Gate.system (hf : Gate f) : ∃ S : System n, f ∈ S.rows := by
  obtain ⟨S⟩ := System.empty (n := n)
  obtain ⟨T, _, hT⟩ := System.add_gate hf S
  exact ⟨T, hT⟩

lemma Gate.smooth (hf : Gate f) : ContDiffOn ℝ ω f tile := by
  obtain ⟨S, i, rfl⟩ := hf.system
  obtain ⟨g, he, t, _, hst, hg, _⟩ := exists_extend compact_tile S.cont S.sol
  have hsmooth : ContDiffOn ℝ ω S.y tile := (hg.mono hst).congr he
  exact contDiffOn_pi.mp hsmooth i

lemma laur_smooth (d : Fin n → ℤ) : ContDiffOn ℝ ω (laur d) box := by
  unfold laur
  refine contDiffOn_prod (fun i _ => ?_)
  have hp (k : ℕ) : ContDiffOn ℝ ω (fun x => x i ^ k) box :=
    ((contDiff_apply _ _ _).pow k).contDiffOn
  cases d i with
  | ofNat k => exact hp k
  | negSucc k => exact (hp (k+1)).inv (fun _ hx => pow_ne_zero _ (box_pos hx i).ne')

lemma Ready.smooth (hf : Ready f) : ContDiffOn ℝ ω f box := by
  rcases hf with h|⟨d, u, hu, _, he⟩
  · exact (contDiffOn_const (c := 0)).congr (fun x hx => h x hx)
  · exact ((laur_smooth d).mul (hu.smooth.mono box_tile)).congr (fun x hx => he x hx)

end OAI.NumberTheory.Transcendence.Rect
