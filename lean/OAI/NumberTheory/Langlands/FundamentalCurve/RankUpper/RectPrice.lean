module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.API
public import OAI.NumberTheory.Langlands.ED.SquareLaw.Interpolation
import OAI.NumberTheory.Langlands.ED.Width.WidthPolar

/-! # Prices interpolate along rank-one lines -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper

open ED Matrix

section Diff

variable {A : Type*} [AddCommGroup A]

def AffineStep (f : A → ℝ) (a : A) : Prop :=
  ∀ x, f x + f (x + a + a) = 2 * f (x + a)

theorem AffineStep.nsmul {f : A → ℝ} {a} (h : AffineStep f a) (n : ℕ) :
    AffineStep f (n • a) := by
  intro x
  let d := f (x+a) - f x
  have diff (k : ℕ) : f (x + k • a + a) - f (x + k • a) = d := by
    induction k with
    | zero => simp [d]
    | succ k ih =>
      rw [succ_nsmul, ← add_assoc]
      linarith [h (x + k • a)]
  have lin (k : ℕ) : f (x + k • a) = f x + k*d := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, ← add_assoc, Nat.cast_succ]
      linarith [diff k]
  rw [add_assoc, ← add_nsmul, lin, lin, Nat.cast_add]
  ring

/-- Discrete convex, bounded above ⇒ constant along the step. -/
theorem step_eq (g : A → ℝ) (h : ∀ x, g x ≤ 0) (a : A)
    (hh : ∀ x, 2 * g (x+a) ≤ g x + g (x+a+a)) (x : A) :
    g (x+a) = g x := by
  have aux (a : A) (hh : ∀ x, 2 * g (x+a) ≤ g x + g (x+a+a)) (x : A) :
      g (x+a) ≤ g x := by
    let d := g (x+a) - g x
    by_contra! ha
    have hd : 0 < d := sub_pos.mpr ha
    have grow (k : ℕ) :
        g x + k*d ≤ g (x + k • a) ∧ g (x + k • a) + d ≤ g (x + k • a + a) := by
      induction k with
      | zero => simp [d]
      | succ k ih =>
        rw [succ_nsmul, ← add_assoc, Nat.cast_succ]
        exact ⟨by linarith, by linarith [hh (x + k • a)]⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (-g x / d)
    linarith [(div_lt_iff₀ hd).mp hn, grow n, h (x + n • a)]
  refine le_antisymm (aux a hh x) ?_
  have e : ∀ x, 2 * g (x + -a) ≤ g x + g (x + -a + -a) := by
    intro y
    rw [add_comm (g y)]
    simpa using hh (y + -a + -a)
  simpa using aux (-a) e (x+a)

end Diff

theorem Market.here_pair {W : Type*} (M : Market W) {a b c}
    (h : M.Here a) (m : M.Move [a,a] [b,c]) :
    M.Here b ∧ M.Here c := by
  obtain ⟨x, y, hr⟩ := h
  have hr' : M.run (singles x ++ [a] :: singles y) := by simpa [singles] using hr
  have h' := m _ _ (M.merge hr' hr' ((Interleave.append _ _).both.prepend _ _))
  constructor
  · exact ⟨x ++ x, c :: (y ++ y), by simpa [singles] using h'⟩
  · exact ⟨x ++ x ++ [b], y ++ y, by simpa [singles] using h'⟩

variable {ι : Type} [Fintype ι]

variable {M : Market (Width (ι × Fin 2))}

theorem Moves.here (hm : Moves M) (W) : M.Here W := by
  let P (V : Width (ι × Fin 2)) := ∀ Z, M.Here (Z+V) ↔ M.Here Z
  have step (v) : P (twice v) := by
    intro Z
    constructor
    · exact fun h => (M.here_pair h (hm.forward Z v)).2
    · intro h
      have h' := hm.forward (Z - twice v) v
      dsimp only at h'
      rw [sub_add_cancel] at h'
      exact (M.here_pair h h').1
  have ad {a b} (ha : P a) (hb : P b) : P (a+b) :=
    fun Z => by rw [← add_assoc, hb, ha]
  have hw : P W := by
    have hw : W ∈ AddSubgroup.closure (Set.range Width.sq) := by
      rw [Width.closure_sq]; trivial
    induction hw using AddSubgroup.closure_induction with
    | mem a ha =>
      obtain ⟨x,rfl⟩ := ha
      have h := step ((1/2:ℚ) • x)
      rw [twice, Width.sq_smul, smul_smul] at h
      have h' := ad h h
      rw [← add_smul] at h'
      norm_num at h'
      exact h'
    | zero => intro Z; rw [add_zero]
    | add a b ha hb ha' hb' => exact ad ha' hb'
    | neg a h ih => intro Z; simpa using (ih (Z + -a)).symm
  have h0 : M.Here 0 := ⟨[], [], hm.start⟩
  simpa using (hw 0).mpr h0

variable {x y b : Width (ι × Fin 2) →ₗ[ℚ] ℝ} {G : Matrix ι ι ℂ}

theorem Scores.left_sq (h : Scores x y b G) (u) :
    y (Width.sq (bothRow u 0)) = 0 ∧ b (Width.sq (bothRow u 0)) = 0 := by
  have : GaussRat.toComplex ∘ (0 : ι → GaussRat) = 0 := by ext; simp
  simpa [this] using (h.val u 0).2

theorem Scores.right_sq (h : Scores x y b G) (u) :
    x (Width.sq (bothRow 0 u)) = 0 ∧ b (Width.sq (bothRow 0 u)) = 0 := by
  have : GaussRat.toComplex ∘ (0 : ι → GaussRat) = 0 := by ext; simp
  constructor
  · simpa [this] using (h.val 0 u).1
  · simpa [this] using (h.val 0 u).2.2

private theorem price {β : ℝ} {c : Width (ι × Fin 2) → ℝ} (hm : Moves M)
    (hs : Scores x y b G) (hc : c ≤ cost β x y b) (hc' : M.Sound c) :
    ∃ f ≤ c, f 0 = 0 ∧ ∀ v, AffineStep f (twice v) := by
  obtain ⟨f, hf, hsnd, hf'⟩ := M.separate hm.here hc'
  let C := cost β x y b
  have hle : f ≤ C := hf.trans hc
  refine ⟨f,hf, le_antisymm ?_ ?_, ?_⟩
  · simpa [C,cost] using hle 0
  · simpa [bill] using hsnd [0] hm.start
  have conv (v) (W) :
      2*f (W + twice v) ≤ f W + f (W + twice v + twice v) := by
    have h := hf' _ _ (by simp) (hm.forward W v)
    simp [bill] at h
    linarith
  have pure (v) (h : AffineStep C (twice v)) : AffineStep f (twice v) := by
    have h1 := step_eq (fun W => f W - C W) (fun W => sub_nonpos.mpr (hle W)) (twice v)
      (fun W => by linarith [conv v W, h W])
    intro W
    linarith [h W, h1 W, h1 (W + twice v)]
  rintro w W
  obtain ⟨u,v,rfl⟩ : ∃ u v, w = bothRow u v := by
    refine ⟨fun i => w (i,0), fun i => w (i,1), ?_⟩
    funext ⟨i,j⟩
    fin_cases j <;> rfl
  obtain ⟨k,h⟩ := hm.reverse W u v
  have h' := hf' _ _ (by simp) h
  simp [bill] at h'
  have hp : AffineStep f (twice (bothRow u 0)) := by
    apply pure
    intro V
    simp [C, cost, twice, (hs.left_sq u).1, (hs.left_sq u).2]
    ring
  have hq : AffineStep f (twice (bothRow 0 v)) := by
    apply pure
    intro V
    simp [C, cost, twice, (hs.right_sq v).1, (hs.right_sq v).2]
    ring
  linarith only [hp.nsmul k W, hq.nsmul k (W + k • twice (bothRow u 0)), h',
    conv (bothRow u v) W]

theorem Moves.price_sq {β : ℝ} {c : Width (ι × Fin 2) → ℝ} (hm : Moves M)
    (hs : Scores x y b G) (hc : c ≤ cost β x y b) (hc' : M.Sound c) :
    ∃ f ≤ c, f 0 = 0 ∧ SquareLaw Set.univ (fun W => (f W : ℂ)) := by
  obtain ⟨f,hf,h0,he⟩ := price hm hs hc hc'
  refine ⟨f,hf,h0,?_⟩
  intro W _ v q hq
  let n := q.num.toNat
  let d := q.den
  let r := 1/(2*(d:ℚ))
  have hd : (d:ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have e : (2*n*d : ℕ) • twice (r • v) = q • Width.sq v := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, twice, Width.sq_smul, smul_smul, smul_smul]
    have hn : (n:ℚ) = d * q := by
      rw [show d = q.den by rfl, Rat.den_mul_eq_num, ← Int.cast_natCast]
      unfold n; rw [Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]
    congr 1
    push_cast
    rw [hn]
    unfold r; field_simp
  have h := (he (r • v)).nsmul (2*n*d)
  rw [e] at h
  have := (h W).symm
  rw [two_mul] at this
  dsimp only
  exact_mod_cast this

end OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper
