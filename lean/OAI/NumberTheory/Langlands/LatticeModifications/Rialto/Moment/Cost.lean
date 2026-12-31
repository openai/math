module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.Knot
public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.Roll.Package
public import OAI.NumberTheory.Langlands.LatticeModifications.Algebra

/-!
# Two-clip cost transfer on a counter
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment

open Wall AG

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]

variable (Q : Counter S σ) (u : S.Panel → σ → ℝ)
  (C : Q.M.Crop)

def readFee (i : C.ι) : Q.E →+ ℝ :=
  (C.row i).eval.toAddMonoidHom.comp Q.costs.eCost

omit [Finite σ] in
lemma readFee_apply (i) (a) :
    readFee Q C i a = (C.row i).eval (Q.costs.eCost a) := rfl

omit [Finite σ] in
lemma readFee_nonneg (i) (a) : 0 ≤ readFee Q C i a :=
  (C.row i).eval_nonneg (Q.costs.eff a).effective

@[simp] lemma readFee_top (i) : readFee Q C i Q.desk.top = 1 := by
  simp [readFee_apply, show Q.desk.top = Q.costs.scalar from rfl]

def rowCost (i : C.ι) : Q.desk.Poly →ₗ[ℝ] ℝ :=
  Complex.reLm.comp ((Q.wick C i).restrictScalars ℝ)

lemma rowCost_apply (i) (p) :
    rowCost Q C i p = (Q.wick C i p).re := rfl

lemma rowCost_waxy (hw : Q.Waxy C) {r p} (z : Q.desk.ZeroOn r p) (i)
    (hi : ∀ d ∈ r, readFee Q C i d ≠ 0) (y) :
    rowCost Q C i (p * y) = 0 := by
  rw [rowCost_apply, mul_comm, hw (z.mul y) i hi]; rfl

lemma rowCost_swap (honest : C.Honest) (a d : Q.E) (y) :
    ∑ i, readFee Q C i a * rowCost Q C i (minus Q d * y) =
      ∑ i, readFee Q C i d * rowCost Q C i (minus Q a * y) := by
  simpa [readFee_apply, rowCost_apply, minus, partialLine_apply] using
    congrArg Complex.re (Q.wick_ibp honest a d (-y))

def scroll (a d : Q.E) (w : σ → ℝ) :
    Roll S.Panel C.ι Q.desk.Poly where
  X := xx Q u
  U := minus Q a
  V := minus Q d
  W := ww Q w
  u i := readFee Q C i a
  d i := readFee Q C i d
  cost := rowCost Q C

variable {Q u C} {P : Pattern S.Panel} {n : ℕ} {a d : Q.E}
  {e : ℕ} {w : σ → ℝ}

lemma Knot.bridge (h : Knot Q P u n a d) (hP : P.Sound S.dim) (honest : C.Honest)
    (hw : Q.Waxy C) (hc : Canopy Q u w e) :
    (scroll Q u C a d w).Bridge n P.m e P.north P.east := by
  have le (i) : readFee Q C i d ≤ readFee Q C i a := by
    obtain ⟨v, rfl, _⟩ := h.inner
    rw [map_add]
    exact le_add_of_nonneg_right (readFee_nonneg ..)
  have nz (i) (hi : readFee Q C i d ≠ 0) : readFee Q C i a ≠ 0 :=
    (((readFee_nonneg ..).lt_of_ne hi.symm).trans_le (le i)).ne'
  constructor
  · exact hP.upright
  · intro y
    rw [Roll.total_apply, Roll.total_apply]; exact rowCost_swap Q C honest a d y
  · intro i hi
    simp only [scroll, Roll.bare, north_minus]
    exact rowCost_waxy Q C hw h.raw i (by simp [nz i hi])
  · intro i _
    simp only [scroll, Roll.mark, east_minus]
    exact rowCost_waxy Q C hw h.gap i (by simp)
  · simp only [scroll, Roll.bare, north_minus]
    intro i hi gt
    obtain ⟨v, eq, z⟩ := h.outer
    apply rowCost_waxy Q C hw z
    have hv : readFee Q C i v ≠ 0 := by
      intro zero
      apply gt
      simpa [zero] using congrArg (readFee Q C i) eq
    simp [nz i hi, hv]
  · simp only [scroll, Roll.mark, east_minus]
    intro i hi
    obtain ⟨v, rfl, z⟩ := h.inner
    apply rowCost_waxy Q C hw z
    simpa using hi
  · intro i hi ls len
    exact rowCost_waxy Q C hw (h.high _ len) i (by simpa)
  · obtain ⟨q, upright, z⟩ := hc
    exact ⟨q, upright, fun i _ => rowCost_waxy Q C hw z i (by simp)⟩

section
variable {O : Layer S} {M : Farm O}

/-- Unary charge. -/
def basket (C : M.Crop) (fee : VDivR M.param) (ls : List (Width S.Panel)) : ℝ :=
  ∑ i, (C.row i).eval fee *
    C.mass (ls.map (fun z => M.hrz z.1 - z.2 • M.cl fee)) i

/-- WP charge. -/
def bushel (C : M.Crop) (fee : VDivR M.param) (ξ : EPicR M.special.gd)
    (ψ : ℝ → ℝ) (j : ℝ) (x : Width S.Panel) : ℝ :=
  ∑ i, ψ ((C.row i).eval fee) *
    C.load (M.hrz x.1 + j • ξ - x.2 • M.cl fee) i

end

private lemma basket_row (align : Aligned Q u) (honest : C.Honest)
    (b : Q.E) (ls : List (Width S.Panel)) (i : C.ι) :
    rowCost Q C i (readout (xx Q u) (minus Q b) (ls.map line).prod) =
      C.mass (ls.map (fun z => Q.M.hrz z.1 - z.2 • Q.M.cl (Q.costs.eCost b))) i := by
  simpa [rowCost_apply, map_list_prod, List.map_map, Function.comp_def, readout_heading,
    partialLine_apply, H_heading _ _ _ align] using
      congrArg Complex.re (Q.wick_derivs honest i (ls.map (heading Q u b)))

/-- Unary basket calculation for the marked coupon from the bare one. -/
lemma Knot.basket_price (h : Knot Q P u n a d) (hP : P.Sound S.dim) (align : Aligned Q u)
    (honest : C.Honest) (hw : Q.Waxy C) (hdim : C.dim = S.dim)
    (F : StencilForm S.dim (Width S.Panel)) (K : ℝ)
    (priced : ∀ ls, basket C (Q.costs.eCost a) ls = K * F.table ls) (ls) :
    basket C (Q.costs.eCost d) ls = K * (P.form F).table ls := by
  by_cases len : ls.length = S.dim
  · have bridge := h.bridge hP honest hw (canopy_zero Q u)
    have concl := Roll.Bridge.marked_pair _ F hP bridge K (fun ls _ => by
      simpa [basket, Roll.total_apply, Roll.bare, scroll, basket_row align honest,
        readFee_apply] using priced ls) len
    simpa [basket, Roll.total_apply, Roll.mark, scroll, basket_row align honest,
      readFee_apply] using concl
  · rw [(P.form F).vanish len, mul_zero]
    apply Finset.sum_eq_zero
    intro i _
    rw [honest.vanishes (by rwa [List.length_map, hdim]), mul_zero]

variable {ξ : EPicR Q.M.special.gd}

private lemma bushel_row (align : Aligned Q u) (hξ : Q.L w = ξ) (honest : C.Honest)
    (hdim : C.dim = S.dim + e)
    (b : Q.E) (x : Width S.Panel) (j : ℝ) (i : C.ι) :
    rowCost Q C i
      ((readout (xx Q u) (minus Q b) (line x) + j • ww Q w) ^ (S.dim + e)) =
      C.load (Q.M.hrz x.1 + j • ξ - x.2 • Q.M.cl (Q.costs.eCost b)) i := by
  rw [readout_heading, ww, ← partialLine_apply, ← map_smul, ← map_add,
    rowCost_apply, ← hdim, partialLine_apply, Q.wick_pow honest, Complex.ofReal_re,
    map_add, map_smul, Q.H_hor, hξ, H_heading _ _ _ align, sub_add_eq_add_sub]

/-- WP basket calculation on the marked coupon from that on the bare coupon. -/
lemma Knot.bushel_price (h : Knot Q P u n a d) (hP : P.Sound S.dim) (hn : 0 < n)
    (align : Aligned Q u) (hξ : Q.L w = ξ)
    (honest : C.Honest) (hw : Q.Waxy C) (hdim : C.dim = S.dim + e) (hc : Canopy Q u w e)
    (F : StencilForm S.dim (Width S.Panel))
    {κ : Type*} [Fintype κ] (num : κ → ℕ) (speed : κ → ℝ)
    (dir : κ → Width S.Panel) (hdir : ∀ i, (dir i).2 = 0)
    (j K : ℝ)
    (priced : ∀ x, bushel C (Q.costs.eCost a) ξ id j x =
      n * K * Ribbon.charge num speed dir F x j)
    (ψ : ℝ → ℝ) (h0 : ψ 0 = 0) (x) :
    bushel C (Q.costs.eCost d) ξ ψ j x =
      ψ n * K * Ribbon.charge num speed dir (P.form F) x j := by
  have bridge := h.bridge hP honest hw hc
  have ht : ψ n / n * n = ψ n := div_mul_cancel₀ _ (by positivity)
  have concl := Roll.Bridge.marked_charge _ F num speed dir j hP bridge hdir (n * K)
    (fun y => by
      simpa [bushel, Roll.total_apply, Roll.bare, scroll, bushel_row align hξ honest hdim,
        readFee_apply] using priced y)
    ψ _ h0 ht.symm x
  rw [← ht, mul_assoc _ _ K, mul_assoc]
  simpa [bushel, Roll.total_apply, Roll.mark, scroll, bushel_row align hξ honest hdim,
    readFee_apply] using concl

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment
