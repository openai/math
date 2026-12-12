module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Engine
public import OAI.NumberTheory.Transcendence.MumfordTate.L.TapeBounds
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Budget

import OAI.NumberTheory.Transcendence.MumfordTate.L.InstrBound
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Cell norm and height estimates for the mounted experiment

* Tape denominators. The centers on a special tape are Gaussian
  rationals with small denominator.
* Archimedean bounds. Polynomial extrapolation (degree independent
  of jet length) from slot smallness bounds. Perturbation estimate
  (for March).
* Nonarchimedean bounds. Program and tape costs.
* Average over places. We verify the height criterion for all tubes
  of a fixed format with coefficient height at most m/N, for large
  enough N and then jet length m.

Here and in applications, only height or norm charges **per jet
length** must be effective in outer parameters; charges independent
of jet length can depend arbitrarily on other fixed parameters, and
N need not be effective either.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open Arith Emb MatrixApprox Filter Matrix
open Real (exp)
open Fintype (card)

namespace Tape

def Gaussian (t : Tape qbar) (d : ℕ) (ι : qbar) : Prop :=
  ∀ i j, ∃ s t' : ℤ, (d:qbar) * t.center i j = s + t' * ι

variable {t : Tape qbar} {a : ℚ} {H : ℝ} {d : ℕ} {ι : qbar}

lemma sq_of_I (hι : (ι:ℂ) = Complex.I) : ι ^ 2 = -1 := by
  apply Subtype.ext
  simp [hι]

lemma Special.gaussian (h : t.Special a H) :
    ∃ (d : ℕ) (ι : qbar), 0 < d ∧ d ≤ H ∧ (ι:ℂ) = Complex.I ∧ t.Gaussian d ι := by
  let ι : qbar := ⟨Complex.I, (Complex.isIntegral_I ℚ)⟩
  obtain ⟨d, hd, hd', clr⟩ := h.cleared
  refine ⟨d, ι, hd, hd', rfl, fun i j => ?_⟩
  obtain ⟨s,t',h⟩ := clr i j
  exact ⟨s,t', Subtype.ext (by simpa [ι] using h)⟩

lemma Gaussian.isIntegral (h : t.Gaussian d ι) (hι : (ι:ℂ) = Complex.I)
    (i j : ℕ) : IsIntegral ℤ ((d:qbar) * t.center i j) := by
  have hι' : IsIntegral ℤ ι := IsIntegral.of_pow (n:=2) (by decide)
    ((sq_of_I hι).symm ▸ isIntegral_one.neg)
  obtain ⟨_,_,e⟩ := h i j
  rw [e]
  exact (isIntegral_intCast _).add ((isIntegral_intCast _).mul hι')

lemma Special.H_ge (h : t.Special a H) : 1 ≤ H :=
  (Nat.one_le_cast.mpr h.depth_pos).trans h.depth_le

lemma Special.finiteBudget (h : t.Special a H)
    (G : t.Gaussian d ι) (hd : d ≠ 0) (hι : (ι:ℂ) = Complex.I)
    {K : Type} [NormedField K] [IsUltrametricDist K]
    (φ : qbar →+* K) (q : ℕ) :
    (t.map φ).Budget q H (denomCost K d) :=
  ⟨h.H_ge, h.depth_le, fun j _ => h.size_le j, denomCost_nonneg _ _,
    fun i _ j _ => norm_le_denomCost hd (G.isIntegral hι i j) φ⟩

end Tape

lemma budget_denomCost {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (hd : d ≤ exp r)
    {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] :
    Budget (fun v : Emb K => denomCost (completedAt v.base) d) r := by
  have b := Budget.arch (K := K) hr
  have b' := b.sub_log (y:=d) (fun v => by
    simpa using v.abv_intCast_le (z:=(d:ℤ)) (a:=r) (by simpa using hd))
  refine b'.of_le (fun _ => denomCost_nonneg ..) (fun v => ?_)
  unfold denomCost
  rw [norm_inv, ← map_natCast v.cHom, norm_cHom]
  cases max_choice 1 (v.abv d)⁻¹ with
  | inl h => rw [h, Real.log_one]; exact b'.nonneg v
  | inr h => rw [h, Real.log_inv, sub_eq_add_neg]; exact le_add_of_nonneg_left (b.nonneg v)

lemma denomCost_eq_zero {K : Type} [NormedField K] {d : ℕ} (hd : ‖(d:K)‖ = 1) :
    denomCost K d = 0 := by simp [denomCost, hd]

/-! ## Archimedean estimates -/

section

open Polynomial Metric

private lemma at_reverse (P : ℂ[X]) {z : ℂ} (hz : z ≠ 0) :
    P.reverse.eval z = P.eval z⁻¹ * z ^ P.natDegree := by
  let := invertibleOfNonzero (inv_ne_zero hz)
  rw [eval, eval, ← eval₂_reverse_mul_pow (RingHom.id ℂ) z⁻¹ P,
    invOf_eq_inv, inv_inv, mul_assoc, ← mul_pow, inv_mul_cancel₀ hz, one_pow, mul_one]

/-- From a small circle to 1. -/
private lemma at_one {P : ℂ[X]} {d : ℕ} (hd : P.natDegree ≤ d)
    {H r : ℝ} (hr : 0 ≤ r) (h : ∀ z : ℂ, ‖z‖ = exp (-r) → ‖P.eval z‖ ≤ exp H) :
    ‖P.eval 1‖ ≤ exp (H + d*r) := by
  rw [← show P.reverse.eval 1 = P.eval 1 by rw [at_reverse P one_ne_zero]; simp]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U:=closedBall 0 (exp r))
    isBounded_closedBall P.reverse.differentiable.diffContOnCl ?_
    (by simpa using Real.one_le_exp hr)
  intro z hz
  rw [frontier_closedBall 0 (Real.exp_ne_zero r), mem_sphere, dist_zero_right] at hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ Real.exp_ne_zero _)
  rw [at_reverse P hz0, norm_mul, norm_pow, hz, Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (h _ (by rw [norm_inv, hz, Real.exp_neg]))
    (pow_le_pow_right₀ (Real.one_le_exp hr) hd) (by positivity) (Real.exp_nonneg _)

private lemma schwarz {P : ℂ[X]} {H r : ℝ} (hr : 0 < r)
    (h : ∀ z : ℂ, ‖z‖ ≤ exp r → ‖P.eval z‖ ≤ exp H) :
    ‖P.eval 0 - P.eval 1‖ ≤ exp (H+1-r) := by
  rw [← dist_eq_norm, dist_comm, Real.exp_sub]
  simpa using Complex.dist_le_div_mul_dist_of_mapsTo_ball P.differentiable.differentiableOn
    (R₁:=exp r) (R₂:=exp (H+1)) (c:=0) (by
      intro z hz
      rw [mem_ball, dist_zero_right] at hz
      rw [mem_closedBall, dist_eq_norm]
      refine (norm_sub_le _ _).trans
        ((add_le_add (h z hz.le) (h 0 (by rw [norm_zero]; positivity))).trans ?_)
      rw [← mul_two, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp 1]) (Real.exp_nonneg _))
    (z:=1) (by simpa using Real.one_lt_exp_iff.mpr hr)

end

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  {C : Core T F} {ρ : GQ →* GL T ZHat}
  {n : ℕ} [NeZero n] {c : Costs}
  (p : Kit C c) (b : Block C ρ n)
  {K : Type}

namespace Kit

local notation "here" => algebraMap qbar ℂ

/-- Degree charge (fixed through jet growth). -/
def shape (k : ℕ) : ℕ := 4 * width k p.sc.len

open Polynomial in
private lemma line (q k m : ℕ) (g : GQ) (u : T → ZMod n) (z v : T → ℂ) (a : ℕ → ℂ)
    (i j) :
    ∃ P : ℂ[X], P.natDegree ≤ p.shape k ∧
      ∀ x, P.eval x = p.cell b q k m here g u (z + x • v) a i j := by
  let Z r := Polynomial.C (z r) + X * Polynomial.C (v r)
  let A r := Polynomial.C (a r)
  let φ := Polynomial.C.comp (here)
  let G := p.cell b q k m φ g u Z A
  refine ⟨G i j, ?_, fun x => ?_⟩
  · rw [shape, ← mul_one (4*_)]
    refine (b.stat u q).fee_gate_change (g:=φ) (f:=Fee.degree ℂ) (z:=Z) (a:=A)
      (fun _ => (natDegree_C _).le) ?_ p.sc
      (fun r _ => (natDegree_C _).le.trans (Nat.zero_le 1)) k
      (p.tape.map g) m i j
    exact fun r => natDegree_add_le_of_degree_le ((natDegree_C _).le.trans (Nat.zero_le _))
      ((natDegree_mul_C_le ..).trans natDegree_X.le)
  · change (G.map (evalRingHom x)) i j = _
    have φx : (evalRingHom x).comp φ = here := RingHom.ext fun _ => eval_C
    have Zx : evalRingHom x ∘ Z = z + x • v := by
      funext r
      change eval x (Polynomial.C (z r) + X * Polynomial.C (v r)) = z r + x * v r
      rw [eval_add, eval_mul, eval_X, eval_C, eval_C]
    have Ax : evalRingHom x ∘ A = a := funext fun _ => eval_C
    rw [map_cell, φx, Zx, Ax]

namespace Stock

variable {p b} {q k m : ℕ} {X D : ℝ} (h : p.Stock b q k X D m)
  {a : ℕ → ℂ} {z z' : T → ℂ}

include h

lemma extend (φ : qbar →+* ℂ) (g : GQ) (u : T → ZMod n)
    {r : ℝ} (hr : 0 ≤ r) (hz : ‖z‖ ≤ exp r) (ha : ∀ j, ‖a j‖ ≤ 1) :
    MatSmall (c.H * m + p.shape k * r) (p.cell b q k m φ g u z a) := by
  obtain ⟨g',rfl⟩ := exists_comp_galois here φ
  change MatSmall _ (p.cell b q k m ((here).comp g'.toRingHom) g u z a)
  rw [cell_galois]
  intro i j
  obtain ⟨P,hd,ev⟩ := line p b q k m (g'*g) (labAct ρ g' u) 0 z a i j
  simp only [zero_add] at ev
  rw [← one_smul ℂ z, ← ev]
  refine at_one hd hr (fun x hx => ?_)
  rw [ev]
  refine h.small _ _ (le_trans ?_ h.radius) ha i j
  rw [norm_smul, hx]
  exact (mul_le_mul_of_nonneg_left hz (Real.exp_nonneg _)).trans
    (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])

/-- Move the de Rham offset by at most exp(-r). -/
lemma perturb (g : GQ) (u : T → ZMod n)
    (hz : ‖z‖ + 1 ≤ exp (m/D))
    {r : ℝ} (hr : 0 < r) (dist : ‖z-z'‖ ≤ exp (-r))
    (ha : ∀ j, ‖a j‖ ≤ 1) :
    MatSmall (c.H*m + 1 - r)
      (p.cell b q k m here g u z a - p.cell b q k m here g u z' a) := by
  intro i j
  obtain ⟨P,-,ev⟩ := line p b q k m g u z (z'-z) a i j
  have hw := schwarz (P:=P) (H:=c.H*m) hr (fun x hx => by
    rw [ev]
    refine h.small g u ((norm_add_le ..).trans ((add_le_add le_rfl ?_).trans hz)) ha i j
    rw [norm_smul, norm_sub_rev]
    exact (mul_le_mul hx dist (norm_nonneg _) (Real.exp_nonneg _)).trans
      (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]))
  rw [ev, ev, zero_smul, add_zero, one_smul, add_sub_cancel] at hw
  exact hw

end Stock

/-! ## Nonarchimedean estimates -/

lemma finite (q k : ℕ) :
    ∃ (U : ℝ) (d d' : ℕ), p.shape k ≤ U ∧ 0 < d ∧ d ≤ c.H ∧
      ∀ {K : Type} [NormedField K] [IsUltrametricDist K]
        (φ : qbar →+* K) (m : ℕ) (g : GQ) (u : T → ZMod n)
        {r : ℝ} (_ : 0 ≤ r) {z : T → K} (_ : ‖z‖ ≤ exp r)
        {a : ℕ → K} (_ : ∀ j, ‖a j‖ ≤ 1),
        MatSmall (2 * c.H ^ 2 * c.B ^ 5 * m * denomCost K d
          + U * (denomCost K d' + r))
          (p.cell b q k m φ g u z a) := by
  obtain ⟨d, ι, hd, hdH, hι, G⟩ := p.special.gaussian
  obtain ⟨d', V, _, hV, cost⟩ := b.program_cost q p.sc k
  let U := max (V * p.sc.len) (p.shape k)
  refine ⟨U, d, d', le_max_right .., hd, hdH, ?_⟩
  intro K _ _ φ m g u r hr z hz a ha
  have sm := (p.special.finiteBudget G hd.ne' hι (φ.comp g.toRingHom) p.sc.len).finite_gate
    m (b.program φ u q z p.sc a k)
    (fun i hi x y j =>
      cost φ u hr hz (fun l => (ha l).trans (Real.one_le_exp hr)) i hi j x y)
  refine sm.mono ?_
  rw [add_mul, mul_right_comm _ (denomCost K d), mul_right_comm _ (m:ℝ), mul_right_comm V]
  have := denomCost_nonneg K d
  have := denomCost_nonneg K d'
  gcongr
  · exact_mod_cast p.len
  · exact le_max_left ..

lemma finite_good (q k : ℕ) [NormedField K] [IsUltrametricDist K]
    (φ : qbar →+* K)
    (good : ∀ d : ℕ, 0 < d → d ≤ c.H → ‖(d:K)‖ = 1)
    (R : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ (g : GQ) (u : T → ZMod n)
      {z : T → K} (_ : ‖z‖ ≤ R)
      {a : ℕ → K} (_ : ∀ j, ‖a j‖ ≤ 1),
      MatSmall (c.H * m) (p.cell b q k m φ g u z a) := by
  obtain ⟨U,d,d',_,hd,hdH,h⟩ := p.finite b q k
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (U * (denomCost K d' + max R 0)))] with m hm g u z hz a ha
  refine (h φ m g u (le_max_right R 0)
    (hz.trans ((le_max_left ..).trans (ExpTower.self_le_exp _))) ha).mono ?_
  rw [denomCost_eq_zero (good d hd hdH), mul_zero, zero_add]
  exact hm.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) c.H_ge)

end Kit

/-! ## Tube costs -/

variable {B J : Type} [Fintype B] [Fintype J]

namespace Tube

variable (L : Tube B J)

def entries (i : B × J) : qbar := L.coeff i.1 i.2

def height : ℝ := affineHeight L.entries

def cost (v : Emb qbar) : ℝ := v.arch (card J) + v.logsAff L.entries

lemma budget : Budget L.cost (card J + L.height) :=
  (budget_arch (Nat.cast_nonneg _)).add (budget_logsAff (Set.finite_range _))

omit [Fintype B] [Fintype J] in
lemma fill_bound [NormedField K] (φ : qbar →+* K)
    {R : ℝ} (hR : 1 ≤ R) (h : ∀ i j, ‖φ (L.coeff i j)‖ ≤ R)
    {Y : Matrix B J K} (hY : ∀ i j, ‖Y i j‖ ≤ 1) (i j) :
    ‖L.fill φ Y i j‖ ≤ R := by
  rw [fill, of_apply]
  split
  · exact (hY i j).trans hR
  · exact h i j

omit [DecidableEq T] in
lemma local_bound (v : Emb qbar) (π : T → B)
    {Y} (hY : ∀ i j, ‖Y i j‖ ≤ 1) {x} (hx : ‖x‖ ≤ 1) :
    ‖(L.fill v.cHom Y *ᵥ x) ∘ π‖ ≤ exp (L.cost v) := by
  have fin := Set.finite_range L.entries
  have h := L.fill_bound v.cHom
    (Real.one_le_exp ((budget_logsAff fin).nonneg v))
    (fun i j => by rw [norm_cHom]; exact v.abv_le_exp_logsAff fin (i,j)) hY
  refine (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr (fun i => ?_)
  have hs (j) : ‖L.fill v.cHom Y (π i) j * x j‖ ≤ exp (v.logsAff L.entries) := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm x j).trans hx)).trans (h _ _)
  rw [Function.comp_apply, mulVec, dotProduct, cost, Emb.arch]
  split
  · rw [Real.exp_add]
    refine (norm_sum_le_of_le _ (fun j _ => hs j)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (ExpTower.self_le_exp _) (Real.exp_nonneg _)
  · rename_i hv
    rw [zero_add]
    have := completedAt.isUltrametricDist hv
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_nonneg _) (fun j _ => hs j)

open scoped Matrix.Norms.Operator

variable [NormedField K]

def boundAt (φ : qbar →+* K) := card J * max 1 ‖L.coeff.map φ‖

lemma boundAt_nonneg (φ : qbar →+* K) : 0 ≤ L.boundAt φ := by
  unfold boundAt
  positivity

omit [DecidableEq T] in
lemma fixed_bound {S I : Type} (φ : qbar →+* K) (π : T × S → B)
    {Y} (hY : ∀ i j, ‖Y i j‖ ≤ 1) {x} (hx : ∀ i, ‖x i‖ ≤ 1) (i : I) (s : S) :
    ‖dr π (L.fill φ Y) x i s‖ ≤ L.boundAt φ := by
  refine (pi_norm_le_iff_of_nonneg (L.boundAt_nonneg φ)).mpr (fun j =>
    (norm_le_pi_norm (L.fill φ Y *ᵥ x i) (π (j,s))).trans ?_)
  refine (linfty_opNorm_mulVec ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (hx i)).trans (opNorm_le_card (by positivity) ?_))
  exact L.fill_bound φ (le_max_left ..)
    (fun _ _ => ((L.coeff.map φ).entry_le_opNorm ..).trans (le_max_right ..)) hY

end Tube

namespace Kit

variable {k : ℕ}

/-- Height criterion for any tube with affordable coefficient height. -/
lemma eventually_light (B J : Type) [Fintype B] [Fintype J]
    (q : ℕ) (hk : 0 < k) :
    ∀ᶠ N : ℝ in atTop, ∀ᶠ m : ℕ in atTop,
      ∀ L : Tube B J, L.height ≤ m/N → p.Light b q k m L := by
  obtain ⟨U,d,d',hu,_,hd,fin⟩ := p.finite b q k
  have hU := (Nat.cast_nonneg _).trans hu
  obtain ⟨D, stock⟩ := (p.stocks b q hk (X:=1) le_rfl).exists
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (U*2)] with N hN hn
  have ht : Tendsto (fun m : ℕ => (m:ℝ)/N) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hN
  filter_upwards [stock, ht.eventually (eventually_ge_atTop ((d':ℝ) + card J))]
    with m st hm L hL
  have bd := budget_denomCost (K:=qbar) c.H_nonneg (hd.trans (ExpTower.self_le_exp _))
  have bd' := budget_denomCost (K:=qbar) (Nat.cast_nonneg d') (ExpTower.self_le_exp _)
  have fast : 0 ≤ 2*c.H^2*c.B^5*m := by positivity
  have env := (budget_arch (mul_nonneg c.H_nonneg (Nat.cast_nonneg m))).add
    ((bd.mul fast).add ((bd'.add L.budget).mul hU))
  refine ⟨_, env.light, env.nonneg, env.mean_le.trans ?_, ?_⟩
  · rw [show c.D * m = c.H*m + (2*c.H^2*c.B^5*m*c.H + m) by unfold Costs.D; ring]
    refine add_le_add le_rfl (add_le_add le_rfl ?_)
    rw [← add_assoc]
    calc
      _ ≤ U * (m/N + m/N) := mul_le_mul_of_nonneg_left (add_le_add hm hL) hU
      _ ≤ _ := by
        rw [← two_mul, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans
          (le_of_eq (mul_div_cancel₀ _ hN.ne'))
  · intro v g u π Y hY x hx a ha
    have hr := L.budget.nonneg v
    have hz := L.local_bound v π hY hx
    rw [Emb.arch]
    split
    · rename_i hv
      rcases v with ⟨v,φ⟩
      change v = none at hv
      subst v
      let w : Emb qbar := ⟨none,φ⟩
      refine (st.extend w.cHom g u hr hz ha).mono ?_
      refine add_le_add le_rfl (le_trans ?_ (le_add_of_nonneg_left
        (mul_nonneg fast (bd.nonneg w))))
      exact mul_le_mul hu (le_add_of_nonneg_left (bd'.nonneg w)) hr hU
    · rename_i hv
      rw [zero_add]
      have := completedAt.isUltrametricDist hv
      exact fin v.cHom m g u hr hz ha

/-- In particular, eventual for any fixed tube. -/
lemma fixed_light (q : ℕ) (hk : 0 < k) (L : Tube B J) :
    ∀ᶠ m in atTop, p.Light b q k m L := by
  obtain ⟨N,hN,h⟩ := ((eventually_gt_atTop 0).and
    (p.eventually_light b B J q hk)).exists
  have ht : Tendsto (fun m : ℕ => (m:ℝ)/N) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hN
  filter_upwards [h, ht.eventually (eventually_ge_atTop L.height)] with m h hm
  exact h L hm

end Kit

end OAI.NumberTheory.Transcendence.MumfordTate.L
