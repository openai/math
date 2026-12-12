module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.Jet
public import OAI.NumberTheory.Transcendence.Exponential.Transport.SmallPoly
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Budget
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support

/-!
# Height cost of jet evaluation

Joint over arbitrarily many requests and symbol polynomials at *one*
chart point. We use this per grid block, before a separate absolute
clipping theorem. A deliberately broad height bound as the number of
differentiations grows slowly: log-cost per differentiation down each
branch is at most a constant times the number of differentiations.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport.PeakDrive.Jet

open MvPolynomial Real Filter Arith

variable {ι J : Type} [Fintype ι] [Fintype J]

/-! ### Placewise coefficient bounds -/

private def Bnd (v : Emb qbar) (a : ℝ) (f : MvPolynomial J qbar) : Prop :=
  ∀ m, v.abv (coeff m f) ≤ exp a

namespace Bnd
variable {v : Emb qbar} {a b : ℝ} {f g : MvPolynomial J qbar}

section
omit [Fintype J]

lemma mono (hf : Bnd v a f) (h : a ≤ b) : Bnd v b f :=
  fun m => (hf m).trans (exp_le_exp.mpr h)

lemma mul (hf : Bnd v a f) (hg : Bnd v b g) {t : ℝ} (hs : f.support.card ≤ exp t) :
    Bnd v (v.arch t + (a+b)) (f*g) := by
  intro m
  rw [f.as_sum, Finset.sum_mul, coeff_sum_apply]
  apply v.abv_sum_le_of_card hs
  intro e _
  have h : coeff m (monomial e (coeff e f) * g) =
      if e ≤ m then coeff e f * coeff (m - e) g else 0 :=
    coeff_monomial_mul' m e (coeff e f) g
  rw [h]
  split
  · exact v.abv_mul_le (hf _) (hg _)
  · simp [exp_nonneg]

lemma small (hf : SmallPoly a f) : Bnd v (v.arch a) f := by
  intro m
  unfold Emb.arch
  split
  · rcases v with ⟨_|_,σ⟩
    · exact hf.house σ m
    · contradiction
  · rw [exp_zero]
    exact (Emb.isIntegral_iff _).mp (hf.integral _) _ ‹_›

end

lemma natCast {n : ℕ} (h : n ≤ exp a) :
    v.abv n ≤ exp (v.arch a) := by
  simpa using v.abv_intCast_le (z := n) (by simpa)

lemma lowerBnd {n : ℕ} (hn : n ≤ exp b) (hf : Bnd v a f) (hd : f.totalDegree ≤ n)
    (i : Option J) : Bnd v (v.arch b + a) (lower n i f) := by
  intro m
  by_cases h : coeff m (lower n i f) = 0
  · simp [h,exp_nonneg]
  obtain ⟨-,k,hk,e,he⟩ := coeff_lower i hd h
  rw [he]
  exact v.abv_mul_le (natCast ((Nat.cast_le.mpr hk).trans hn)) (hf e)

omit [Fintype J] in
lemma evalBound {x : J → qbar} {s L : ℝ} (hb : 0 ≤ b)
    (hx : ∀ i, v.abv (x i) ≤ exp b)
    (hf : Bnd v a f) (hd : f.totalDegree ≤ L)
    (hs : f.support.card ≤ exp s) :
    v.abv (eval x f) ≤ exp (v.arch s + (a + L*b)) := by
  rw [f.as_sum,map_sum]
  apply v.abv_sum_le_of_card hs
  intro m hm
  rw [eval_monomial]
  refine v.abv_mul_le (hf _) ((v.abv_prod_le (fun i _ => v.abv_pow_le (hx i) (m i))).trans
    (exp_le_exp.mpr ?_))
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (degree_le_totalDegree hm)).trans hd) hb

end Bnd

variable (D : Table ι J qbar)

/-- Crude local budget at a sufficiently large request degree. -/
private structure Stage (d : ℕ) (v : Emb qbar) (t : ℝ) : Prop where
  i_le : Fintype.card ι ≤ d
  j_le : Fintype.card J ≤ d
  nonneg : 0 ≤ t
  bnd (i j) : Bnd v t (D i j)
  supp (i j) : (D i j).support.card ≤ d
  degree (i j) : (D i j).totalDegree ≤ d

private lemma eventual_stage :
    ∀ᶠ d : ℕ in atTop, ∃ t, Emb.Budget t d ∧ ∀ v, Stage D d v (t v) := by
  let y := fun k : Σ i, Σ j, (D i j).support => coeff k.2.2.val (D k.1 k.2.1)
  have hy := Set.finite_range y
  have h : ∀ᶠ d in atTop, ∀ i j, (D i j).support.card ≤ d ∧ (D i j).totalDegree ≤ d :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (eventually_ge_atTop _).and (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (Fintype.card ι), eventually_ge_atTop (Fintype.card J),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (affineHeight y)), h]
    with d hi hj ht hd
  refine ⟨_,(Emb.Budget.logsAff hy).mono ht, fun v => ⟨hi,hj,v.logsAff_nonneg hy,
    fun i j m => ?_,fun i j => (hd i j).1,fun i j => (hd i j).2⟩⟩
  by_cases hz : coeff m (D i j) = 0
  · simp [hz,exp_nonneg]
  exact v.abv_le_exp_logsAff hy ⟨i,j,⟨m,mem_support_iff.mpr hz⟩⟩

variable {D} {v : Emb qbar} {d : ℕ} {t : ℝ}

private lemma Stage.act_degree (h : Stage D d v t) (i) (f : MvPolynomial J qbar) :
    (act D i f).totalDegree ≤ f.totalDegree + d := by
  cases i with
  | none => rw [act_none]; omega
  | some i =>
    rw [act_some,diff_apply,add_comm]
    exact totalDegree_finsetSum_le fun j _ =>
      (totalDegree_mul ..).trans (Nat.add_le_add (h.degree i j)
        (degree_lower (some j) (Nat.le_succ f.totalDegree)))

private lemma Stage.act_bnd (h : Stage D d v t) (i)
    {f : MvPolynomial J qbar} {a : ℝ} (hf : Bnd v a f)
    (hd : f.totalDegree ≤ exp d) :
    Bnd v (a + t + 3*v.arch d) (act D i f) := by
  cases i with
  | none =>
    rw [act_none]
    exact hf.mono (by linarith [h.nonneg,v.arch_nonneg (Nat.cast_nonneg d)])
  | some i =>
    intro m
    rw [act_some, diff_apply, coeff_sum_apply,
      show a+t+3*v.arch d = v.arch d + (v.arch d + (t + (v.arch d+a))) by ring]
    refine v.abv_sum_le_of_card (by
      rw [Finset.card_univ]
      exact (Nat.cast_le.mpr h.j_le).trans (add_one_le_exp _ |>.trans' (by linarith)))
      (fun j _ => ?_)
    exact Bnd.mul (h.bnd i j) (Bnd.lowerBnd hd hf le_rfl (some j))
      ((Nat.cast_le.mpr (h.supp i j)).trans (by linarith [add_one_le_exp d])) m

private lemma Stage.support (h : Stage D d v t) {f : MvPolynomial J qbar}
    (hd : f.totalDegree + 1 ≤ exp d) :
    f.support.card ≤ exp ((d : ℝ) ^ 2) := by
  have hf : (f.support.card : ℝ) ≤ ((f.totalDegree : ℝ)+1)^Fintype.card J := by
    exact_mod_cast f.card_support_le
  refine hf.trans ?_
  rw [sq,exp_nat_mul]
  exact (pow_le_pow_left₀ (by positivity) hd _).trans
    (pow_le_pow_right₀ (one_le_exp (by positivity)) h.j_le)

private lemma Stage.bound_raw (h : Stage D d v t)
    (x : J → qbar) {L : ℝ} (hL : L + 1 ≤ exp d)
    {n : ℕ} (hn : n ≤ d) {r : MvPolynomial ι qbar} {f : MvPolynomial J qbar}
    (hr : r.totalDegree ≤ n) (hf : f.totalDegree + (n : ℝ)*d ≤ L)
    {a b : ℝ} (ha : Bnd v a r) (hb : Bnd v b f) :
    v.abv (raw D x n r f) ≤
      exp (a + b + v.arch ((d:ℝ)^2) + L * v.logsAff x + n * (t + 5*v.arch d)) := by
  have hx := Set.finite_range x
  induction n generalizing r f a b with
  | zero =>
    rw [raw_zero, Nat.cast_zero, zero_mul, add_zero,
      show a + b + v.arch ((d:ℝ)^2) + L * v.logsAff x =
        a + (v.arch ((d:ℝ)^2) + (b + L * v.logsAff x)) by ring]
    simp only [Nat.cast_zero, zero_mul, add_zero] at hf
    refine v.abv_mul_le (by simpa using! ha 0)
      (Bnd.evalBound (v.logsAff_nonneg hx) (v.abv_le_exp_logsAff hx) hb hf
        (h.support ((add_le_add_left hf 1).trans hL)))
  | succ n ih =>
    have hd := add_one_le_exp d
    rw [raw_succ,Nat.cast_succ]
    rw [show a + b + v.arch ((d:ℝ)^2) + L * v.logsAff x + (n + 1) * (t + 5*v.arch d) =
        v.arch d + (v.arch d + a + (b+t+3*v.arch d) + v.arch ((d:ℝ)^2) +
          L * v.logsAff x + n * (t + 5*v.arch d)) by ring]
    refine v.abv_sum_le_of_card (by
      rw [Finset.card_univ,Fintype.card_option,Nat.cast_add,Nat.cast_one]
      exact (add_le_add_left (Nat.cast_le.mpr h.i_le) _).trans hd) (fun i _ => ?_)
    refine ih (by omega) (degree_lower i hr) ?_
      (Bnd.lowerBnd ((Nat.cast_le.mpr hn).trans (by linarith)) ha hr i)
      (h.act_bnd i hb ?_)
    · rw [Nat.cast_succ, add_mul] at hf
      have hdeg := Nat.cast_le (α := ℝ) |>.mpr (h.act_degree i f)
      rw [Nat.cast_add] at hdeg
      linarith
    · linarith [show 0 ≤ (n.succ : ℝ)*d by positivity]


public lemma factorial_le_exp_sq (d : ℕ) : d.factorial ≤ exp ((d:ℝ)^2) := by
  refine (Nat.cast_le.mpr (Nat.factorial_le_pow d)).trans ?_
  rw [sq,exp_nat_mul,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp d]) _

/-- Height bound uniform in the family size. -/
public lemma eventual_height (D : Table ι J qbar) :
    ∀ᶠ d : ℕ in atTop,
      ∀ M : ℝ, (d:ℝ)^2 ≤ M → 2*M + 1 ≤ exp d →
      ∀ (x : J → qbar) (H : Type) (r : H → MvPolynomial ι qbar) (f : H → MvPolynomial J qbar),
        (∀ i, (r i).totalDegree ≤ d) →
        (∀ i, SmallPoly M (r i)) → (∀ i, SmallPoly M (f i)) →
        affineHeight (fun i => jet D x d (r i) (f i)) ≤
          9 * M + 2 * M * affineHeight x := by
  filter_upwards [eventual_stage D] with d hd
  obtain ⟨t,ht,h⟩ := hd
  intro M hm hM x H r f hr ha hb
  have hm0 : 0 ≤ M := (sq_nonneg _).trans hm
  have hx := Set.finite_range x
  open Emb.Budget in
  have budget : Emb.Budget
      (fun v => v.arch M + v.arch M + v.arch ((d:ℝ)^2) +
        2*M * v.logsAff x + d * (t v + 5*v.arch d))
      (9*M + 2*M*affineHeight x) :=
    (((((arch hm0).add (arch hm0)).add (arch (sq_nonneg _))).add
      ((logsAff hx).const_mul (by positivity))).add
      ((ht.add ((arch (by positivity)).const_mul (by positivity))).const_mul (by positivity))).mono
        (by linarith)
  refine (budget.sub_log (y := d.factorial) ?_).affineHeight_le (fun v i => ?_)
  · intro v
    apply le_trans (Bnd.natCast (factorial_le_exp_sq d))
    apply exp_le_exp.mpr
    have ha := v.arch_nonneg hm0
    have hb := v.arch_nonneg (Nat.cast_nonneg d)
    have hl := v.logsAff_nonneg hx
    have hn := ht.nonneg v
    exact ((le_add_of_nonneg_left (add_nonneg ha ha)).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  · rw [jet_apply, inv_mul_eq_div]
    exact v.abv_div_le ((h v).bound_raw x hM le_rfl (hr i)
      (by linarith [(hb i).degree]) (Bnd.small (ha i)) (Bnd.small (hb i))) _

end OAI.NumberTheory.Transcendence.Exponential.Transport.PeakDrive.Jet
