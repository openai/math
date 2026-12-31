module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Wired
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Matching.Rate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Repeat

/-!
# Exact paired calibration
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open Matrix
variable (M : ModeAlg) {ι κ τ : Type}

namespace Matching

variable {w : Ctx Noise} (m : Matching w)

def badgeBottom (X : M.Sq w.pos) :=
  M.chorus M.mass (m.two M X)

/-- Raw paired-mass multiplier (not including per-badge scales). -/
def yield (X : M.Sq w.pos) : ℝ :=
  (M.mass.factorial : ℝ) ^ Fintype.card (w.pos ⊕ w.pos) * M.det (m.two M X)

lemma coupling_swap : M.coupling m.swap = m.J M := by
  classical
  ext i j : 1
  rw [ModeAlg.coupling, of_apply, J_apply]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨rfl,_⟩
    exact (m.swap_swap _).symm
  · rintro rfl
    exact ⟨m.swap_swap _, m.swap_ne _⟩

lemma wire_swap :
    M.wire m.swap = M.attach ((4 : ℝ) • M.eye _) (M.eye _) (m.passive M) := by
  classical
  rw [ModeAlg.wire, coupling_swap, passive, M.eye_eq,
    ModeAlg.attach, conjTranspose_one]

lemma halfPass_swap : M.halfPass m.swap = 0 := by
  classical
  rw [ModeAlg.halfPass, ← diagonal_zero]
  congr 1
  funext ⟨i,_⟩
  cases i with
  | inl => rfl
  | inr i => exact ite_eq_right (m.swap_ne _)

lemma badgeBottom_of [Fintype κ] (f : w.pos ↪ κ) {A : M.Sq κ} {X : M.Sq w.pos}
    (h : A.submatrix f f = X) (u : ℝ) :
    m.badgeBottom M X = M.wired m.swap u - (M.active f)ᴴ * A * M.active f := by
  rw [M.active_submatrix, h, ModeAlg.wired, halfPass_swap, smul_zero, add_zero,
    add_sub_right_comm, wire_swap, badgeBottom, ModeAlg.chorus]
  classical
  congr 1
  · change _ = (M.attach _ _ _ - M.attach X 0 0).submatrix Prod.fst Prod.fst
    rw [← M.attach_sub, sub_zero, sub_zero]
    rfl
  · rw [M.eye_eq]

lemma yield_pair :
    ∃ c > 0, ∀ x y : Noise, (pair x y).yield M (center M _) = c * det x y ^ M.a := by
  refine ⟨(M.mass.factorial : ℝ) ^ Fintype.card ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) *
    (4/3 : ℝ) ^ M.a, ?_, fun x y => ?_⟩
  · have := Nat.factorial_pos M.mass
    positivity
  rw [yield, det_two_pair, ← mul_assoc]

open scoped ModeAlg.BlockNorm
variable {M m} {X : M.Sq w.pos}

lemma yield_pos (h : M.PD (m.one M X)) : 0 < m.yield M X :=
  mul_pos (pow_pos (by exact_mod_cast Nat.factorial_pos _) _) (((pd_two ..).mpr h).det_pos)

lemma smooth_yield {k : WithTop ℕ∞} (h : M.PD (m.one M X)) :
    ContDiffAt ℝ k (m.yield M) X :=
  contDiffAt_const.mul (smooth_det_two h)

lemma deriv_yield {z : ℝ → M.Sq w.pos} {D : M.Sq w.pos} {s : ℝ}
    (h : M.PD (m.one M (z s))) (hz : HasDerivAt z D s) :
    HasDerivAt (fun t => m.yield M (z t))
      (m.yield M (z s) * M.eval (m.price M (z s)) D) s := by
  rw [yield, mul_assoc]
  exact (deriv_det_two h hz).const_mul _

lemma hermitian_badgeBottom (h : M.PD (m.one M X)) :
    (m.badgeBottom M X).IsHermitian :=
  M.hermitian_chorus _ ((pd_two ..).mpr h).hermitian

variable {V : MatrixVolume.Volume M.n}
  [MatrixVolume.MixedTheorem] [MatrixVolume.RepetitionTheorem]

lemma pollen_badgeBottom (l : MatrixVolume.Laws M.A M.a V) (ha : M.a = M.mass)
    (h : M.PD (m.one M X)) :
    M.pollen V (fun _ => false) (m.badgeBottom M X) = m.yield M X :=
  M.pollen_chorus l ha ((pd_two ..).mpr h)

lemma pollen_badgeBottom_probe (l : MatrixVolume.Laws M.A M.a V) (ha : M.a = M.mass)
    (h : M.PD (m.one M X)) (x : M.Probe w.pos)
    {C : M.Sq Unit} (hc : C.IsHermitian)
    {t : ℝ} (ht : 1 + M.a * (M.tr C - 1) = t) :
    M.pollen V (fun _ => false) (M.attach (m.badgeBottom M X) (M.rod x) C) =
      m.yield M X * max (t + M.eval (m.price M X) (M.square x)) 0 := by
  have hs : M.square (Sum.elim (-x) (0 : M.Probe w.pos)) =
      fromBlocks (M.square x) 0 0 0 := by
    ext (_|_) (_|_) : 1 <;> simp
  have hi : (M.inv (m.two M X)).toBlocks₁₁ = _ := inv_two h
  rw [← pollen_badgeBottom l ha h, badgeBottom, ModeAlg.rod,
    M.pollen_chorus_probe l ha ((pd_two ..).mpr h) _ hc ht,
    hs, M.eval_fromBlocks_zero, hi, map_zero, add_zero,
    price, M.smul_eval, LinearMap.smul_apply, smul_eq_mul, neg_mul, ← sub_eq_add_neg, mul_comm]

end Matching
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
