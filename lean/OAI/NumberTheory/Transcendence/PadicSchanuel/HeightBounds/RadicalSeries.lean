module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.ScalarFrameBounds
public import OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.ScalarGenerators
public import OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.CertificateOperations
public import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.RadicalBranches
public import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.RootExpansions
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals.Evaluation

/-!
# Height bounds for radical series

Derive scalar bounds for the frame decomposition from the monomial estimates by summing
over radical-root orbits. Grouping the orbit controls the coefficient growth of the
expansion.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds
open OAI.NumberTheory.Transcendence.Schanuel Places Calibration
open Polylogarithm FourierFrames PolyAction
open PowerSeries
open Filter Topology

variable {s : Shape} {c : s.Code} {i : s.Q} {N : ℕ}

/-- Negative revenue sought (plus a variable part). -/
def leverage (d : ℕ) : ℝ := 4*d + 2

structure RadicalBounds
    (m : HeightBudget) (a : Shot → EndpointRoots s c i N) (ζ : ℂ)
    (d : ℕ) (K : ℝ) : Prop where
  k : 1 ≤ m.k
  nonneg : 0 ≤ K
  prim : IsPrimitiveRoot ζ N
  rebate (v r b) : m.env v r b → -v.log N ≤ r
  settled (S) : m.good S → (a S).Settled S.v.abv (S.σ ζ)
  root (j : ℤ) : ScalarBound m (fun S => (a S).r i ^ j)
    0 (m.k * (|(j : ℝ)|/N + 10)) (m.k * (|(j : ℝ)|/N + 10))
  mono (u : ↥(s.active c i)) (h : ℕ) :
    ScalarBound m (fun S => monoEval u.val (a S).r ^ h)
      (h/N) (K - (leverage d + u.val i)*h/N) 0
  choose (j : ℤ) (h : ℕ) :
    ScalarBound m (fun _ => ((Ring.choose ((j:ℚ)/N) h : ℚ) : ℂ))
      0 (|(j : ℝ)|/N + 2*h) 0

namespace RadicalBounds

/-! ## Exact formulas for the radicals

We use a common expansion factor `rho` indexed by a (signed)
exponent, so it works directly for both the moving-coordinate powers
and the monomial arguments of the sheet roots. The coefficients
are just choices times powers; compare `Radicals.coeff_pow_root`.
-/

def rho (a : EndpointRoots s c i N) (j : ℤ) : ℂ⟦X⟧ :=
  rescale ((a.r i ^ N)⁻¹) (PowerSeries.binomialSeries ℂ ((j:ℚ)/N))

section
variable (a : EndpointRoots s c i N)

lemma rho_zero : rho a 0 = 1 := by simp [rho]

lemma rho_add (j k : ℤ) : rho a (j+k) = rho a j * rho a k := by
  rw [rho, Int.cast_add, add_div, binomialSeries_add, map_mul]
  rfl

lemma rho_pow (j : ℤ) (h : ℕ) : rho a j ^ h = rho a (j*h) := by
  induction h with
  | zero => simp [rho_zero]
  | succ h ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, rho_add]

lemma rho_cc (j : ℤ) : constantCoeff (rho a j) = 1 := by
  rw [rho, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale,
    coeff_zero_eq_constantCoeff_apply]; simp

lemma coeff_rho (j : ℤ) (t : ℕ) :
    coeff t (rho a j) = (a.r i) ^ (-((N:ℤ)*t)) *
      ((Ring.choose ((j:ℚ)/N) t : ℚ) : ℂ) := by
  rw [rho, coeff_rescale, binomialSeries_coeff, Rat.smul_def, mul_one,
    inv_pow, zpow_neg, zpow_mul, zpow_natCast, zpow_natCast]

variable [NeZero N] {a} {ζ : ℂ}

lemma v_formula (ha : a.Good ζ) :
    ((a.expand ζ).v i).val = C (a.r i) * rho a 1 := by
  apply ha.v_eq
  · rw [map_mul, constantCoeff_C, rho_cc, mul_one]
  · have e : rho a N = 1 + C ((a.r i ^ N)⁻¹) * X := by
      rw [rho, Int.cast_natCast, div_self (by exact_mod_cast NeZero.ne N)]
      have h : PowerSeries.binomialSeries ℂ (1:ℚ) = 1 + X := by
        rw [← Nat.cast_one (R := ℚ), binomialSeries_nat, pow_one]
      rw [h]
      simp
    rw [mul_pow, ← map_pow, rho_pow, one_mul, e, mul_add, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (pow_ne_zero _ (ha.r_ne i)), map_one, mul_one, one_mul, ite_eq_left rfl]

lemma v_zpow (ha : a.Good ζ) (j : ℤ) :
    ((a.expand ζ).v i ^ j).val = C (a.r i ^ j) * rho a j := by
  let P (k : ℤ) := ((a.expand ζ).v i ^ k).val = C (a.r i ^ k) * rho a k
  have step (k : ℤ) : P (k+1) ↔ P k := by
    unfold P
    rw [zpow_add, zpow_add₀ (ha.r_ne i), rho_add, zpow_one, zpow_one, Units.val_mul,
      map_mul, mul_mul_mul_comm (C _), ← v_formula ha]
    exact ⟨((a.expand ζ).v i).isUnit.mul_right_cancel, fun h => by rw [h]⟩
  change P j
  induction j using Int.induction_on with
  | zero => simp [P, rho_zero]
  | succ _ ih => exact (step _).mpr ih
  | pred n ih => exact (step _).mp (by simpa using ih)

lemma mono_v (ha : a.Good ζ) (u : s.Q →₀ ℕ) :
    monoEval u (fun j => ((a.expand ζ).v j).val)
      = C (monoEval u a.r) * rho a (u i) := by
  have e : (fun j => ((a.expand ζ).v j).val)
      = (fun j => C (a.r j)) * (fun j => if i = j then rho a 1 else 1) := by
    funext j
    rw [Pi.mul_apply]
    split
    · subst j; exact v_formula ha
    · rw [mul_one, ha.v_of_ne (by exact Ne.symm ‹_›)]
  rw [e, monoEval_mul, map_monoEval]
  congr 1
  rw [monoEval_prod]
  simp only [ite_pow, rho_pow, one_mul, one_pow, Finset.prod_ite_eq,
    Finset.mem_univ, ↓reduceIte]

lemma w_lim {v : AbsoluteValue ℂ ℝ} (ha : a.Settled v ζ)
    (u : ↥(s.active c i)) (j : ZMod N → ℤ) (t : ℕ) :
    Tendsto
      (fun n => v
        ((∑ h ∈ Finset.range n,
            coeff h (Radicals.cyclicRadicalProduct ζ j) * monoEval u.val a.r ^ h *
              coeff t (rho a ((u.val i:ℤ)*h)))
          - coeff t (∏ b, (a.expand ζ).w (u, b) ^ j b).val))
      atTop (𝓝 0) := by
  simp_rw [← rho_pow]
  apply Radicals.eval_cyclicRadicalProduct ζ j (rho_cc ..)
  · intro b
    rw [ha.good.w_expand_pow, mono_v ha.good, ← mul_assoc, ← map_mul, neg_mul,
      map_neg, neg_mul, sub_eq_add_neg]
  · intro b
    rw [ha.good.w_cc, neg_mul]
    exact ha.branch (u, b)
end

variable [NeZero N]

/-! ## Paying for a whole row

We budget each term in the series defining the price of a whole
sheet orbit, via the `Radicals` coefficient bounds. In particular
the *finite-place* bound uses the finite-difference hypothesis
on the exponents; this is where the cancellation manifests.
-/

def startup (N : ℕ) [NeZero N] : ℝ := (Radicals.norm_coeff_cyclicRadicalProduct_le N).choose

lemma startup_nonneg : 0 ≤ startup N :=
  zero_le_one.trans (Radicals.norm_coeff_cyclicRadicalProduct_le N).choose_spec.1

variable {m : HeightBudget} {a : Shot → EndpointRoots s c i N}
variable {ζ : ℂ} {d : ℕ} {K : ℝ}
variable (h : RadicalBounds m a ζ d K)
include h

lemma H {j : ZMod N → ℤ} (small : ∀ b, |j b| ≤ N)
    (diff : Radicals.cyclicDifference^[d] (fun b => (j b : ZMod N)) = 0) (l : ℕ) :
    ScalarBound m (fun S => coeff l (Radicals.cyclicRadicalProduct (S.σ ζ) j))
      0 (startup N + (4*d+1)*l/N) 0 := by
  simp_rw [← Radicals.map_coeff_cyclicRadicalProduct]
  apply ScalarBound.const
  intro v r b he
  obtain ⟨hr, _, ha⟩ := m.sound he
  rw [affineBudget, mul_zero, add_zero]
  have hp : 0 ≤ startup N := startup_nonneg
  cases v with
  | arch σ =>
    rw [Place.abv_arch, Radicals.map_coeff_cyclicRadicalProduct]
    rw [Place.a_arch] at ha
    calc
      _ ≤ startup N * Real.exp ((l:ℝ)/N) :=
        (Radicals.norm_coeff_cyclicRadicalProduct_le N).choose_spec.2 _ (h.prim.map_of_injective σ.injective) j small l
      _ ≤ Real.exp (startup N + (l:ℝ)/N) := by
        rw [Real.exp_add]
        gcongr
        linarith [Real.add_one_le_exp (startup N)]
      _ ≤ _ := by
        rw [Real.exp_le_exp]
        exact le_trans (by
            apply add_le_add le_rfl
            gcongr
            exact le_mul_of_one_le_left (by positivity) (by simp))
          (le_mul_of_one_le_left (by positivity) ha)
  | fin w =>
    rw [Place.abv_fin]
    refine (Radicals.valuation_coeff_cyclicRadicalProduct_le w.nonarch h.prim j d diff l).trans ?_
    rw [Real.exp_le_exp, mul_comm]
    apply mul_le_mul (h.rebate _ _ _ he) _ (by positivity) hr
    exact le_add_of_nonneg_of_le hp (by gcongr; simp)

lemma rho_cost (j : ℤ) (t : ℕ) :
    ScalarBound m (fun S => coeff t (rho (a S) j))
      0 (10*m.k+(m.k+2)*t + |(j:ℝ)|/N)
        (10*m.k+(m.k+2)*t) := by
  simp_rw [coeff_rho]
  have r := h.root (-((N:ℤ)*t))
  rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, abs_neg,
    abs_of_nonneg (by positivity), mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne N)] at r
  exact (r.mul (h.choose j t)).mono (by simp) (by apply le_of_eq; ring)
    (by linarith [(Nat.cast_nonneg t : (0:ℝ) ≤ t)])

def bond (m : HeightBudget) (N : ℕ) [NeZero N] (K : ℝ) : ℝ :=
  22*m.k + startup N + K + N + 2

omit h in
lemma bond_lb (hK : 0 ≤ K) : 22*m.k ≤ bond m N K := by
  unfold bond
  linarith [startup_nonneg (N := N)]

omit h in
lemma bond_nonneg (hK : 0 ≤ K) : 0 ≤ bond m N K :=
  (mul_nonneg (by norm_num) m.k_pos.le).trans (bond_lb hK)

lemma row (u : ↥(s.active c i)) {j : ZMod N → ℤ}
    (small : ∀ b, |j b| ≤ N)
    (diff : Radicals.cyclicDifference^[d] (fun b => (j b : ZMod N)) = 0) (t : ℕ) :
    ScalarBound m (fun S => coeff t (∏ b, ((a S).expand (S.σ ζ)).w (u, b) ^ j b).val)
      0 (bond m N K + (m.k+2)*t) (bond m N K + (m.k+2)*t) := by
  refine (ScalarBound.geom_inf_blocks (N := N)
    (f := fun l S =>
      coeff l (Radicals.cyclicRadicalProduct (S.σ ζ) j) * monoEval u.val (a S).r ^ l *
        coeff t (rho (a S) ((u.val i:ℤ)*l)))
    (P := startup N + K + (10*m.k + (m.k+2)*t))
    (Q := 10*m.k + (m.k+2)*t) ?_
    (fun S hS => w_lim (h.settled S hS) u j t)).mono le_rfl
    (by unfold bond; linarith [m.k_pos])
    (by linarith [bond_lb (m := m) (N := N) h.nonneg, m.k_pos])
  intro l
  refine (((h.H small diff l).mul (h.mono u l)).mul
    (h.rho_cost _ t)).mono (by simp) ?_ (by simp)
  rw [leverage, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
    abs_of_nonneg (by positivity)]
  exact le_of_eq (by ring)

/-! ## Collecting costs -/

omit h in
/-- Product budgeting. Even for long products we need lift the slope
by just one: assign the spare unit of slope to geometrically summing
each next convolution. The intercept pays one unit per factor. -/
lemma collect {ι : Type*} (F : ι → Shot → (ℂ⟦X⟧)ˣ) (g : Finset ι) {B L : ℝ}
    (price : ∀ i t, ScalarBound m (fun S => coeff t (F i S).val)
      0 (B + L*t) (B + L*t)) (t : ℕ) :
    ScalarBound m (fun S => coeff t (∏ i ∈ g, F i S).val)
      0 (g.card * (B+1) + (L+1)*t)
        (g.card * (B+1) + (L+1)*t) := by
  classical
  induction g using Finset.induction_on generalizing t with
  | empty =>
    simp only [Finset.prod_empty, Units.val_one, coeff_one]
    split
    · subst t
      simpa using (ScalarBound.one (m := m))
    · exact .zero
  | @insert i g hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one, Units.val_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [show ((g.card:ℝ)+1)*(B+1)+(L+1)*t =
      B + g.card*(B+1) + (L+1)*t + 1 by ring]
    refine ScalarBound.geom (f := fun j S =>
      coeff j (F i S).val * coeff (t - j) (∏ k ∈ g, F k S).val) ?_
    intro j hj
    refine ((price i j).mul (ih (t-j))).mono (by simp) ?_ ?_
    · rw [Nat.cast_sub (by omega : j ≤ t)]
      exact le_of_eq (by ring)
    · rw [Nat.cast_sub (by omega : j ≤ t)]
      linarith

/-- Fixed intercept, unrestricted dependence on the active support, etc. -/
def stash (m : HeightBudget) (N : ℕ) [NeZero N] (K : ℝ) (c : s.Code) (i : s.Q) : ℝ :=
  bond m N K + Fintype.card ↥(s.active c i) * (bond m N K + 1)

def cost (m : HeightBudget) (N : ℕ) [NeZero N] (K : ℝ) (c : s.Code) (i : s.Q) (t : ℕ) : ℝ :=
  stash m N K c i + 100*m.k^2*t

omit h in
lemma stash_lb (hK : 0 ≤ K) : 22*m.k ≤ stash m N K c i := by
  have : 0 ≤ bond m N K := bond_nonneg hK
  exact (bond_lb hK).trans (le_add_of_nonneg_right (by positivity))

omit h in
lemma stash_nonneg (hK : 0 ≤ K) : 0 ≤ stash m N K c i :=
  (mul_nonneg (by norm_num) m.k_pos.le).trans (stash_lb hK)

lemma w (j : s.Sheet c i (ZMod N) → ℤ)
    (small : ∀ e, |j e| ≤ N)
    (diff : ∀ u, Radicals.cyclicDifference^[d] (fun b => (j (u, b) : ZMod N)) = 0)
    (t : ℕ) :
    ScalarBound m (fun S => coeff t (∏ e, ((a S).expand (S.σ ζ)).w e ^ j e).val)
      0 (cost m N K c i t) (cost m N K c i t) := by
  have H := collect (fun u S => ∏ b, ((a S).expand (S.σ ζ)).w (u, b) ^ j (u, b))
    Finset.univ (fun u => h.row u (fun b => small (u, b)) (diff u)) t
  simp_rw [Fintype.prod_prod_type]
  rw [Finset.card_univ] at H
  have bd : _ ≤ cost m N K c i t :=
    add_le_add (le_add_of_nonneg_left (bond_nonneg h.nonneg))
      (mul_le_mul_of_nonneg_right (show m.k + 2 + 1 ≤ 100*m.k^2 by nlinarith [h.k])
        (Nat.cast_nonneg _))
  exact H.mono le_rfl bd bd

lemma cost_lb (t : ℕ) :
    22*m.k + (m.k + 2)*t ≤ cost m N K c i t :=
  add_le_add (stash_lb h.nonneg)
    (mul_le_mul_of_nonneg_right (by nlinarith [h.k]) (Nat.cast_nonneg _))

lemma x (t : ℕ) :
    ScalarBound m (fun S => ((a S).expand (S.σ ζ)).x ^ t)
      0 (cost m N K c i t) (cost m N K c i t) := by
  have H := h.root ((N:ℤ)*t)
  simp only [zpow_mul, zpow_natCast, Int.cast_mul, Int.cast_natCast] at H
  rw [abs_of_nonneg (by positivity), mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne N)] at H
  have bd : m.k * (t+10) ≤ cost m N K c i t := by
    linarith [m.k_pos, h.cost_lb t]
  exact H.mono le_rfl bd bd

lemma v (j : ℤ) (small : |j| ≤ N) (t : ℕ) :
    ScalarBound m (fun S => coeff t (((a S).expand (S.σ ζ)).v i ^ j).val)
      0 (cost m N K c i t) (cost m N K c i t) := by
  have p : |(j:ℝ)| / N ≤ 1 :=
    (div_le_one (by exact_mod_cast NeZero.pos N)).mpr (by exact_mod_cast small)
  have p' := mul_le_mul_of_nonneg_left p m.k_pos.le
  refine (((h.root j).mul (h.rho_cost j t)).mono
    (by simp) (by linarith [h.k, h.cost_lb t]) (by linarith [h.k, h.cost_lb t])).congr ?_
  intro S hS
  rw [v_zpow (h.settled S hS).good, coeff_C_mul]

end RadicalBounds
end OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds

/-! ## Plug in the kit -/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds
open OAI.NumberTheory.Transcendence.Schanuel Places Calibration TorusPaths
open Filter

theorem ScalarFrameBound.of_generatorBounds (kits : GeneratorBoundsExist) : ScalarFrameBound := by
  intro I p n L hp C z t tc P B A s hs r e arc
  filter_upwards [kits A arc s hs (leverage r.R) (by unfold leverage; positivity)] with i hkit
  intro N _ M c fuel
  obtain ⟨K,hK,kit⟩ := hkit N M
  let m := heightBudget M arc s
  let q := e.dir .v .w
  refine ⟨RadicalBounds.stash m N K c q, RadicalBounds.stash_nonneg hK, ?_⟩
  intro U hU
  have cap : RadicalBounds m (fun S => M.stay arc S r c e U) M.ζ r.R K := {
    k := (C.one_lt_k i).le
    nonneg := hK
    prim := M.ζ_prim
    rebate := fun _ _ _ h => (neg_le_abs _).trans (Envelope.logN h)
    settled := fun _ h => Marks.Good.settled h fuel hU
    root := kit.root U q
    mono := by
      intro u h
      obtain ⟨fits, pos, src, dst⟩ := fuel _ u.property
      exact kit.mono U (hU.elim (· ▸ src) (· ▸ dst)) u.val fits pos q h
    choose := kit.choose }
  have small (j : ℤ) (hj : j.natAbs < N) : |j| ≤ (N:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hj.le
  exact {
    x := cap.x
    v := fun l j hj => cap.v j (small _ hj) l
    w := fun l j hj low => cap.w j (fun e => small _ (hj e)) low l }

end OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds
