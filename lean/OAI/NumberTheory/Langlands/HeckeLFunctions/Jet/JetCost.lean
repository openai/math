module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Probe
import OAI.Analysis.Langlands.Square.SquareDecomp

/-!
# Physical cost comparison

Paper 3 `det:contraction`, `det:basic` in the form used for Probe. In each
price space, test numbers c paid for by any ordinary lift plus projective
error to a designated Hilbert tensor t. Transport to a larger ring or
contracting price, with projective errors. To test a rational tensor x,
it suffices to check *its own lifts*, thanks to the cheap
lift lemma; to test a trace, the price identity suffices.
-/

@[expose] public section

noncomputable section

open OAI.Analysis.Langlands

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open CategoryTheory FundamentalCurve Forms
open scoped InnerProductSpace

variable {k : Type} [Field k] [Points k] {R : CommAlgCat.{0} k}
variable {a : Trop.Price k R}

/-- Realize a rational tensor at the price. -/
def realize (a : Trop.Price k R) : Square ℚ (Phi R) →ₗ[ℚ] PSquare ℝ a.q.H :=
  Square.mapP_rat ℝ a.q.of.toAddMonoidHom

@[simp] theorem realize_sq (p) :
    realize a (Square.sq ℚ p) = PSquare.sq ℝ (a.q.of p) :=
  Square.mapP_rat_sq ..

/-- Cost lower bound modulo projective error. -/
def Pays (a : Trop.Price k R) (t : PSquare ℝ a.q.H) (c : ℝ) : Prop :=
  ∀ {x D}, Phi.SquareLift x D → c ≤ a |D| + ‖t - realize a x‖
theorem Test.map_realize (e : Test a) (x) :
    PSquare.map e.f (realize a x) = realize e.b (Square.map (Phi.map e.inc) x) := by
  induction x using Square.induction_on with
  | zero => simp only [map_zero]
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | mul p q =>
    simp only [realize, Square.map_mul, Square.mapP_rat_mul, PSquare.map_mul,
      LinearMap.toAddMonoidHom_coe, e.f_of]

theorem Test.norm_map_le (e : Test a) (t) :
    ‖PSquare.map e.f t‖ ≤ ‖t‖ :=
  calc
    _ ≤ ‖e.f‖ ^ 2 * ‖t‖ :=
      (PSquare.map e.f).le_of_opNorm_le (PSquare.norm_map_le _) t
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) e.contract)

theorem Test.pays (e : Test a) {t c} (h : Pays e.b (PSquare.map e.f t) c) :
    Pays a t c := by
  intro x D hx
  apply (h (hx.map e.inc)).trans
  rw [← e.map_realize, ← map_sub, ← Trop.map_abs]
  exact add_le_add (e.cost (abs_nonneg _)) (e.norm_map_le _)

theorem Pays.change {t t' c c'} (h : Pays a t' c') (hc : c + ‖t' - t‖ ≤ c') :
    Pays a t c := by
  intro x D hx
  have h₁ := hc.trans (h hx)
  linarith [norm_sub_le_norm_sub_add_norm_sub t' t (realize a x)]

theorem pays_lim {t c} (h : ∀ ε > 0, Pays a t (c - ε)) :
    Pays a t c :=
  fun hx => le_of_forall_pos_le_add fun ε he => sub_le_iff_le_add.mp (h ε he hx)

variable [Points.HeightAPI k]

lemma pos_lift (hR : Trop.ManyUnits k R) (p : Phi R) : ∃ D, 0 ≤ D ∧ Phi.Lift p D := by
  obtain ⟨d, hd, u, hu, hu0, -⟩ := Phi.unit_coord hR p
  refine ⟨_, ?_, Phi.lift_of_term hd hu.isTerm⟩
  apply smul_nonneg (by positivity)
  apply Trop.le_of_exp
  intro t
  rw [map_zero, WithZero.exp_zero, BillAtom.Coord.term, Trop.exp_eval_of_tuple]
  exact le_trans (by rw [hu0, map_one])
    (Finset.le_sup (f := fun i => t.val (u i)) (Finset.mem_univ none))

/-- Cheap lift: projective error pays for any change to a rational tensor. -/
theorem cheap (hR : Trop.ManyUnits k R) (x : Square ℚ (Phi R)) {c : ℝ}
    (hc : ‖realize a x‖ < c) :
    ∃ D, Phi.SquareLift x D ∧ a |D| < c := by
  obtain ⟨d,r,v,hr,rfl,hle⟩ := Square.exists_twice_rat a.q.of.toAddMonoidHom x hc
  choose D hD hv using fun i => pos_lift hR (v i)
  refine ⟨∑ i, r i • D i, .sum (fun i _ => (hv i).squareLift.smul _), lt_of_le_of_lt ?_ hle⟩
  have hsum : |∑ i, r i • D i| ≤ ∑ i, |r i • D i| :=
    abs_le'.mpr ⟨Finset.sum_le_sum (fun _ _ => le_abs_self _), by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun _ _ => neg_le_abs _⟩
  apply le_trans (a.mono hsum)
  rw [map_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hab : |r i • D i| = D i + D i := by
    rcases hr i with hi|hi <;>
      simp only [hi, neg_smul, two_smul, abs_neg, abs_of_nonneg (add_nonneg (hD i) (hD i))]
  rw [hab, map_add, LinearMap.toAddMonoidHom_coe, RatPSD.norm_of_sq, a.q_lift hR (hv i), two_mul]

/-- To pay at a rational tensor it suffices to consider lifts of it. -/
theorem pays_realize (hR : Trop.ManyUnits k R) {y : Square ℚ (Phi R)} {c}
    (hy : ∀ D, Phi.SquareLift y D → c ≤ a |D|) :
    Pays a (realize a y) c := by
  intro x D hx
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨E, hE, hle⟩ := cheap (a := a) hR (y - x) (lt_add_of_pos_right _ he)
  have h : Phi.SquareLift y (D + E) := by simpa using hx.add hE
  apply ((hy _ h).trans (a.mono (abs_add_le D E))).trans
  rw [map_add, add_assoc]
  rw [map_sub] at hle
  exact add_le_add le_rfl hle.le

theorem pays_trace (hR : Trop.ManyUnits k R) (t : PSquare ℝ a.q.H) :
    Pays a t |PSquare.lift (innerSL ℝ) t| := by
  let tr : PSquare ℝ a.q.H →L[ℝ] ℝ := PSquare.lift (innerSL ℝ)
  have bound : ‖tr‖ ≤ 1 :=
    (PSquare.norm_lift_le _).trans (norm_innerSL_le ℝ)
  intro x D hx
  have eq : tr (realize a x) = a D := by
    induction hx with
    | @sq p D h =>
      rw [realize_sq, PSquare.lift_sq]
      change ⟪a.q.of p, a.q.of p⟫_ℝ = _
      rw [real_inner_self_eq_norm_sq, RatPSD.norm_of_sq]
      exact a.q_lift hR h
    | principal h => rw [map_zero, map_zero, a.eq_zero h]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
    | smul _ _ hx => rw [map_smul, map_rat_smul, hx, map_smul]
  calc
    |tr t| = |tr (realize a x) + tr (t - realize a x)| := by rw [map_sub, add_sub_cancel]
    _ ≤ _ + _ := abs_add_le _ _
    _ ≤ _ := add_le_add (eq ▸ a.abs_le D) (by
      simpa only [Real.norm_eq_abs, one_mul] using tr.le_of_opNorm_le bound _)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open CategoryTheory FundamentalCurve Forms

variable {d : ℕ}

private lemma norm_sq_err {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} {δ R : ℝ} (he : ‖u - v‖ ≤ δ) (hR : ‖v‖ ≤ R) :
    ‖2 • PSquare.sq ℝ u - 2 • PSquare.sq ℝ v‖ ≤ 2 * (δ * (δ + R + R)) := by
  have hu : ‖u‖ ≤ δ + R :=
    (norm_le_norm_sub_add u v).trans (add_le_add he hR)
  rw [← smul_sub, PSquare.sq_sub_sq, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul]
  simp only [Nat.cast_ofNat, Real.norm_ofNat]
  exact mul_le_mul_of_nonneg_left
    ((PSquare.norm_mul_le ℝ _ _).trans (mul_le_mul he
      ((norm_add_le u v).trans (add_le_add hu hR)) (norm_nonneg _) ((norm_nonneg _).trans he)))
    (by norm_num)

/-- Signed list tensor. -/
def invoice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : Bool → Fin d → E) :
    PSquare ℝ E :=
  cash fun σ r => 2 • PSquare.sq ℝ (v σ r)

lemma map_invoice {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (v : Bool → Fin d → E) :
    PSquare.map L (invoice v) = invoice (fun σ r => L (v σ r)) := by
  simp only [invoice, cash, map_sub, map_sum, map_nsmul, PSquare.map_sq]

variable {k : Type} [Field k] [Points k] {R : CommAlgCat.{0} k} {a : Trop.Price k R}

private lemma invoice_err (v : Bool → Fin d → a.q.H) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε / 2 ∧ ∀ (e : Test a) (u : Bool → Fin d → e.b.q.H),
      (∀ σ r, ‖u σ r - e.f (v σ r)‖ ≤ δ) →
        ‖invoice u - PSquare.map e.f (invoice v)‖ ≤ ε / 2 := by
  let g (σ : Bool) (x : ℝ) := ∑ r, 2 * (x * (x + ‖v σ r‖ + ‖v σ r‖))
  have cg (σ) : Continuous (g σ) := by unfold g; fun_prop
  let f x := g false x + g true x
  obtain ⟨δ, hp, hd⟩ := Metric.continuousAt_iff.mp
    (((cg false).add (cg true)).continuousAt (x := 0)) (ε / 2) (half_pos he)
  change ∀ ⦃x⦄, dist x 0 < δ → dist (f x) (f 0) < ε / 2 at hd
  let d' := min (δ / 2) (ε / 2)
  have hp' : 0 < d' := lt_min (half_pos hp) (half_pos he)
  have h0 : f 0 = 0 := by simp [f, g]
  have h : f d' ≤ ε / 2 := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs, ← dist_zero_right, ← h0]
    apply (hd _).le
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hp']
    exact (min_le_left ..).trans_lt (half_lt_self hp)
  refine ⟨d', hp', min_le_right .., ?_⟩
  intro e u hu
  rw [map_invoice]
  unfold invoice cash
  rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hv p : ‖e.f p‖ ≤ ‖p‖ := by simpa only [one_mul] using e.f.le_of_opNorm_le e.contract p
  exact (norm_sub_le ..).trans ((add_le_add
    (norm_sum_le_of_le _ (fun r _ => norm_sq_err (hu false r) (hv _)))
    (norm_sum_le_of_le _ (fun r _ => norm_sq_err (hu true r) (hv _)))).trans h)

lemma pays_invoice [Points.HeightAPI k] (v : Bool → Fin d → a.q.H) {c : ℝ}
    (h : ∀ δ > 0, ∃ (e : Test a) (x : Bool → Fin d → Phi e.S),
      (∀ σ r, ‖e.b.q.of (x σ r) - e.f (v σ r)‖ ≤ δ) ∧
      ∀ D, Phi.SquareLift (cash fun σ r => 2 • Square.sq ℚ (x σ r)) D →
        c - δ ≤ e.b |D|) :
    Pays a (invoice v) c := by
  apply pays_lim
  intro ε he
  obtain ⟨δ, hp, hle, he'⟩ := invoice_err v ε he
  obtain ⟨e, x, hx, hc⟩ := h δ hp
  apply e.pays
  refine Pays.change (pays_realize e.good hc) ?_
  have hm : realize e.b (cash fun σ r => 2 • Square.sq ℚ (x σ r)) =
      invoice (fun σ r => e.b.q.of (x σ r)) := by
    simp only [cash, invoice, map_sub, map_sum, map_nsmul, realize_sq]
  rw [hm]
  exact (add_le_add le_rfl (he' e _ hx)).trans (by linarith)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
