module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.CMNegative
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Guard

/-!
# Coarse bins for negative comparisons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Neg

variable {N d J : ℕ}

/-- Gaussian integer with unsigned coordinates. -/
def up (x : Tint N) : GaussianInt :=
  ⟨x.re.val, x.im.val⟩

lemma reduce_up [NeZero N] (x : Tint N) : reduceTint N (up x) = x := by
  ext <;> simp [up]

lemma complex_up (x : Tint N) : (up x : ℂ) = unsigned x := by
  apply Complex.ext <;> simp [up, unsigned]

/-- Both coordinates away from the edges. -/
def Guarded (R : ℝ) (x : Tint N) : Prop := Guard R x.re ∧ Guard R x.im

lemma up_sub [NeZero N] {R : ℝ} {x y : Tint N} (hy : Guarded R y) {u : GaussianInt}
    (h : x-y = reduceTint N u) (hu : ‖(u : ℂ)‖ ≤ R) :
    up x - up y = u := by
  obtain ⟨hy₁,hy₂⟩ := hy
  rw [sub_eq_iff_eq_add'.mp h, sub_eq_iff_eq_add']
  ext
  · exact hy₁.val_add (u := u.re) (by
      simpa using (Complex.abs_re_le_norm _).trans hu)
  · exact hy₂.val_add (u := u.im) (by
      simpa using (Complex.abs_im_le_norm _).trans hu)

private def code (a b : ℕ) [NeZero a] [NeZero b] :
    ZMod (a*b) ≃ Fin a × Fin b :=
  (ZMod.finEquiv _).toEquiv.symm.trans finProdFinEquiv.symm

private lemma code_bound (a b : ℕ) [NeZero a] [NeZero b] {x y : ZMod (a*b)}
    (h : (code a b x).1 = (code a b y).1) :
    |(x.val : ℝ) - y.val| ≤ b := by
  have hv (n : ℕ) [NeZero n] (i : Fin n) : (ZMod.finEquiv n i).val = i.val := by
    cases n with
    | zero => exact Fin.elim0 i
    | succ => rfl
  have he (x : ZMod (a*b)) : (x.val : ℝ) =
      (code a b x).2.val + (b : ℝ) * (code a b x).1.val := by
    conv_lhs => rw [← (code a b).symm_apply_apply x]
    change ((ZMod.finEquiv _ (finProdFinEquiv (code a b x))).val : ℝ) = _
    rw [hv]
    exact_mod_cast rfl
  have hx (x : ZMod (a*b)) : ((code a b x).2.val : ℝ) < b := by
    exact_mod_cast (code a b x).2.isLt
  rw [he x, he y, h, add_sub_add_right_eq_sub]
  rw [abs_sub_le_iff]
  constructor
  · exact (sub_le_self _ (Nat.cast_nonneg _)).trans (hx x).le
  · exact (sub_le_self _ (Nat.cast_nonneg _)).trans (hx y).le

private def coded (a b : ℕ) [NeZero a] [NeZero b] : BinKit (a*b) where
  Bin := Fin a × Fin a
  Rest := Fin b × Fin b
  split := (QuadraticAlgebra.equivProd _ _).trans
    (((code a b).prodCongr (code a b)).trans (Equiv.prodProdProdComm ..))

/-- Coarse precision exponent 80. -/
structure BinFine (B : BinKit N) (L : ℝ) : Prop where
  card : (Nat.card B.Bin : ℝ) ≤ cost L 201
  short {x y : Tint N} (h : (B.split x).1 = (B.split y).1) :
    ‖((up x - up y : GaussianInt) : ℂ)‖ ≤ N * cost L (-80)

variable {L : ℝ} [Tall L]

private lemma fine_coded (a b : ℕ) [NeZero a] [NeZero b]
    (ha : cost L 99 ≤ a) (ha' : (a : ℝ) ≤ cost L 100) :
    BinFine (coded a b) L where
  card := by
    change (Nat.card (Fin a × Fin a) : ℝ) ≤ _
    rw [Nat.card_prod, Nat.card_fin, Nat.cast_mul]
    refine le_trans (mul_le_mul ha' ha' (Nat.cast_nonneg _) (cost_pos ..).le) ?_
    rw [← cost_add]
    exact cost_le (by decide)
  short {x y} h := by
    have hr := code_bound a b (x := x.re) (y := y.re) (by exact (Prod.mk.inj h).1)
    have hi := code_bound a b (x := x.im) (y := y.im) (by exact (Prod.mk.inj h).2)
    rw [map_sub, complex_up, complex_up]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im, Nat.cast_mul, mul_comm (a:ℝ), mul_assoc]
    refine le_trans (add_le_add hr hi) ?_
    rw [← mul_two]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (cost_pos ..).le)
    rw [← cost_add]
    exact le_trans (by norm_num) ((tall_cost L).trans (cost_le (by decide)))

lemma exists_binFine (hN : cost L 2000 ≤ N) (hp : ∃ k : ℕ, N = 5^k) :
    ∃ B : BinKit N, BinFine B L := by
  have h100 := ((cost_zero L).ge.trans (cost_le (by decide : (0 : ℤ) ≤ 100)))
  obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near h100 (by norm_num : (1:ℝ) < 5)
  rw [pow_succ] at hi'
  have hi'' : cost L 99 ≤ (5:ℝ)^i := by
    rw [← mul_le_mul_iff_left₀ (cost_pos L 1), ← cost_add]
    exact hi'.le.trans (by gcongr; exact le_trans (by norm_num) (tall_cost L))
  obtain ⟨k,rfl⟩ := hp
  have hk : i ≤ k := by
    refine (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 5)).le_iff_le.mp ?_
    push_cast at hN
    exact hi.trans ((cost_le (by decide)).trans hN)
  rw [show (5 : ℕ)^k = 5^i * 5^(k-i) by rw [← pow_add, Nat.add_sub_of_le hk]]
  exact ⟨_, fine_coded _ _ (by simpa using hi'') (by simpa using hi)⟩

/-- Every coordinate guarded. -/
def Safe (L : ℝ) (p : Packet N d) (x : W N d J) : Prop :=
  ∀ l j, Guarded (N * cost L (-50)) (p.paint x l j)

lemma usual_safe (p : Packet N d) (hN : cost L 2000 ≤ N)
    (hd : (d : ℝ) ≤ Real.exp L) (hJ : (J : ℝ) ≤ Real.exp L) :
    Usual (cost L (-40)) (Safe (J := J) L p) := by
  have : Huge L N := ⟨hN⟩
  have := huge_neZero L N
  have h1 : 1 ≤ N * cost L (-50) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hN (cost_pos ..).le)
    rw [← cost_add, ← cost_zero L]
    exact cost_le (by decide)
  have h := usual_guard_rel h1 le_rfl
  have h' := (h.fst.meet h.snd).equiv (QuadraticAlgebra.equivProd (-1) 0)
  exact (Usual.all_fin hd (fun l =>
    (Usual.all_fin hJ (fun j => (h'.equiv (Units.mulLeft (p.β l))).eval j)).eval l)).relax
      (by decide)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Neg
