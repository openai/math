module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.ExposureAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.Fill
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.ReadCost

/-!
# Test kits

Organize data for the exposure inequalities: scales, budget, box,
filled transversal. Record arithmetic progression error rules and
physical interpretation of the tile-top reading.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tile

open Real ArithmeticGeometry.Langlands.Pack Digit
open scoped Pointwise

class HProd : Prop where
  fresh {Ω α : Type} (p : FinLaw Ω) (X : Ω → α) (β : Type) [Fintype β] [Nonempty β] :
    (p.prod (FinLaw.unif β)).entropy (fun x => (X x.1,x.2)) =
      p.entropy X + log (Fintype.card β)
  full (α : Type) [Fintype α] [Nonempty α] :
    (FinLaw.unif α).entropy id = log (Fintype.card α)

structure Kit (r c f : ℕ) where
  W : Box ℝ
  valid : W.Valid
  S : Tile c f
  prec : ℝ
  scales : Scales c f W.m prec
  R : Rate r
  budget : W.err ≤ R.J
  fill : Filled S W.pts

variable {Ω α β : Type} {r c f m n : ℕ}

lemma sep_mesh {d : ℝ} {t : Set ℝ} (h : Sep d t) {l : ℝ} (hl : exp d ≤ l) :
    t.Pairwise (fun a b => 1 ≤ l * |a-b|) := by
  intro a ha b hb hab
  rw [← Real.dist_eq]
  simpa [← exp_add] using mul_le_mul hl (h a ha b hb hab) (exp_pos _).le
    ((exp_pos _).le.trans hl)

namespace Kit
variable (k : Kit r c f)


abbrev hull (n : ℕ) : Set ℝ := n • k.W.carrier

abbrev L := k.fill.point

lemma plus {x y} (hx : x ∈ k.hull m) (hy : y ∈ k.hull n) :
    x+y ∈ k.hull (m+n) := by
  rw [hull, add_nsmul]
  exact Set.add_mem_add hx hy

lemma minus {x} (hx : x ∈ k.hull n) : -x ∈ k.hull n := by
  have e : -k.hull n = k.hull n := by
    unfold hull
    rw [← neg_nsmul, k.valid.symm]
  rw [← e]
  exact Set.neg_mem_neg.mpr hx

lemma single {x} (h : x ∈ k.W.carrier) : x ∈ k.hull 1 := by simpa [hull] using h

lemma zero (n) : 0 ∈ k.hull n := by
  induction n with
  | zero => simp [hull]
  | succ n ih => simpa using k.plus ih (k.single k.valid.zero)

lemma hull_mono (h : m ≤ n) : k.hull m ⊆ k.hull n := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  exact fun x hx => by simpa using k.plus hx (k.zero i)

lemma two : k.hull 2 = k.W.carrier - k.W.carrier := by
  rw [hull, two_nsmul, sub_eq_add_neg, k.valid.symm]

lemma point (x) : k.L x ∈ k.hull 2 := by
  rw [k.two, Box.carrier, ← Finset.coe_sub]
  exact k.fill.mem x

lemma m_le : k.W.m ≤ log (Fintype.card (Digit c)) := by
  rw [ZMod.card, ← Real.log_exp k.W.m]
  apply Real.log_le_log (exp_pos _)
  push_cast
  exact k.scales.coarse

lemma shift_card : (k.fill.shifts.card : ℝ) ≤ exp (k.R.cost 1) := by
  apply le_of_mul_le_mul_right _ (exp_pos (k.W.m-k.W.err))
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left k.valid.size (by positivity)
    _ ≤ 6 * N c := k.fill.cost
    _ ≤ exp 6 * exp (k.W.m+1) := mul_le_mul (by linarith [add_one_le_exp 6])
      k.scales.coarse' (N_pos _).le (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add,← exp_add,exp_le_exp]
      have h := k.R.cost_step 0
      rw [k.R.cost_zero] at h
      linarith [k.budget,k.R.base16]

variable [HAPI] (p : FinLaw Ω)

lemma cheap {X : Ω → ℝ} (hn : n ≤ 64) (h : ∀ x, X x ∈ k.hull n) :
    p.entropy X ≤ k.W.m + k.R.J := by
  obtain ⟨s,hs,hh⟩ := k.valid.double
  exact (HAPI.card p s (fun x => hh (k.hull_mono hn (h x))) hs).trans
    (add_le_add le_rfl k.budget)

lemma close_rep (X : Ω → Digit c) :
    Close k.R p (N (c+f)) 1 (fun x => k.L (X x))
      (fun x => Cell.val (X x, k.S.rep (X x))) := by
  let e x := N (c+f) * (k.L (X x) - Cell.val (X x, k.S.rep (X x)))
  refine ⟨fun x => ↑⌊e x⌋, ?_, fun x => ?_⟩
  · refine (HAPI.mono p (fun x => ⌊e x⌋) ?_).trans
      (HAPI.card p _ (fun x => k.fill.near (X x)) k.shift_card)
    exact fun _ _ => congrArg _

  · change |Int.fract (e x)| ≤ _
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le.trans (k.R.size_one _)

lemma close_top (X : Ω → Cell c f) :
    Close k.R p (N (c+f)) 3 (fun x => Cell.val (X x))
      (fun x => k.L (X x).1 + residue c (k.S.top (X x))) :=
  ((k.close_rep p (fun x => (X x).1)).add (Tile.close_top k.R p k.S X)).symm.also
    fun _ => by ring

lemma close_mesh {X Y : Ω → ℝ} (h : ∀ x, dist (X x) (Y x) ≤ exp (-k.prec)) :
    Close k.R p (N (c+f)) 0 X Y := by
  apply Close.bound
  intro x
  rw [abs_mul, abs_of_pos (N_pos _), ← Real.dist_eq]
  refine (mul_le_mul k.scales.full' (h x) dist_nonneg (exp_pos _).le).trans ?_
  rw [← exp_add,Rate.size,exp_le_exp]
  linarith [k.R.cost16 0]

/-- Recovery entropy at mesh precision with side information. -/
lemma code {X Y : Ω → ℝ} (h : Close k.R p (N (c+f)) n X Y)
    (A : Ω → α) (B : Ω → β)
    (hy : ∀ x y, A x = A y → Y x = Y y)
    (hx : ∀ x y, A x = A y → ⌊N (c+f)*X x⌋ = ⌊N (c+f)*X y⌋ → B x = B y) :
    p.entropy B ≤ p.entropy A + k.R.cost (n+2) := by
  refine (HAPI.via p A _ ?_).trans (add_le_add le_rfl h.floor_entropy)
  intro x y a e
  rw [hy x y a, sub_left_inj] at e
  exact hx x y a e

omit [HAPI] in
lemma cell_inj {x y : Cell c f}
    (e : ⌊N (c+f)*Cell.val x⌋ = ⌊N (c+f)*Cell.val y⌋) : x = y := by
  apply (merge c f).injective
  rw [← Digit.floor_toReal (merge c f x), ← Digit.floor_toReal (merge c f y)]
  exact congrArg (Int.cast : ℤ → Digit (c+f)) e

lemma cover_entropy {X : Ω → Cell c f} {Y : Ω → ℝ}
    (h : Close k.R p (N (c+f)) n (fun x => Cell.val (X x)) Y)
    {S d} (cov : Cover k.prec d S) (hy : ∀ x, Y x ∈ S) :
    p.entropy X ≤ d + k.R.cost (n+3) := by
  obtain ⟨t,ht,hcover⟩ := cov
  choose Z hz hyz using fun x => hcover _ (hy x)
  have hc := h.trans (k.close_mesh p hyz)
  rw [Nat.max_zero] at hc
  refine (k.code p hc Z X (fun _ _ => id) (fun _ _ _ => cell_inj)).trans ?_
  exact add_le_add (HAPI.card p t hz ht) le_rfl

end Kit
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tile
