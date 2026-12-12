module

public import OAI.NumberTheory.Transcendence.Exponential.Instructions.Defs
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Spec
import OAI.NumberTheory.Transcendence.Exponential.Lift.Issue
import OAI.NumberTheory.Transcendence.Exponential.Lift.Budget
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Closing the lift estimates

We prove `NoLift` from `NoColumn`, by finishing the estimates for
column instruction gates. The board parameters were chosen with
this in mind; in particular:

* many more rows than columns; very many columns too. Auxiliary
  overheads are row-proportional with a low cost (insensitive
  to the column count); they hold all the X/Y variables and
  the lower monomials.
* the carrier, cells, etc. have polynomially many variables.
  The degree for power registers is much higher, allowing
  interpolation on the large central boxes, yet a low-complexity
  representation for the purposes of the drive (which needs
  only log-degree small).
* rank budget strikes a balance: we can afford action in a tile
  at polynomial drive-localization scale, with tile coordinates and
  the resulting offsets absorbed in the
  gap between argument range U and modulus n.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift
namespace Config
open Probe Drive PolyAction MatrixApprox Layout Instructions
open Matrix Filter Fintype Real
open scoped Kronecker

set_option synthInstance.maxSize 1024

variable (P : Config)

/-! ### Dimensions -/

lemma pop : 0 < P.B.n := NeZero.pos _

lemma cardW : card P.B.W ≤ P.B.b := by
  simpa using P.valid.card_W

lemma cardI (i) : card (P.B.I i) ≤ P.B.b := by
  simpa using P.valid.card_I i

lemma cardV : card P.V ≤ P.B.b := by
  simpa using P.s.card_Mon

lemma cardInputs : card P.s.ι ≤ P.B.b := by
  simpa using P.s.card_ι

lemma cardCol : card P.B.Col = P.B.b ^ 500 := (card_fin _).trans P.valid.c_eq

lemma cardAxis : card P.L.Axis ≤ P.B.b ^ 502 := by
  rw [card_prod]
  change card P.B.Col * card P.V ≤ _
  scl only [P.cardCol, P.cardV, P.large]

lemma cardCell : card P.L.Cell ≤ P.B.b ^ 10502 := by
  rw [card_prod, card_fin P.B.r]
  change card P.B.Col * _ ≤ _
  scl only [P.cardCol, P.valid.r_eq, P.large]

lemma cardKey : card P.Key ≤ P.B.b ^ 5 := by
  rw [card_sigma]
  have hslot : P.B.L ≤ P.B.b := P.valid.L_eq.trans_le P.valid.b_low
  have hs : P.B.s ≤ P.B.b := (Nat.le_self_pow (by decide) _).trans P.valid.b_low
  have hib := P.valid.ib_le.trans hs
  calc
    _ ≤ ∑ _i : P.B.Island, P.B.b * P.B.b := Finset.sum_le_sum fun i _ => by
      rw [card_prod, card_fin]
      exact Nat.mul_le_mul hslot (P.cardI i)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, card_option, card_fin, smul_eq_mul]
      scl only [P.large, hib]

lemma cardLens : card P.L.Lens ≤ P.B.b ^ 10010 := by
  rw [card_prod, card_prod, card_fin]
  scl only [P.large, P.valid.r_eq, P.cardKey, P.cardV]

lemma powerPage : P.degree = P.pages * P.B.b ^ 50000 := P.degree_eq

lemma pages_pos : 0 < P.pages := NeZero.pos _

lemma degree_pos : 0 < P.degree := by
  rw [P.powerPage]; exact Nat.mul_pos P.pages_pos (pow_pos (NeZero.pos _) _)

lemma pages_log : log P.pages ≤ (P.B.b : ℝ) ^ 103 := by
  scl unfold [pages] only [P.cardW, P.valid.n_high, P.pop, P.large]

lemma degree_log : log (P.degree + 1) ≤ (P.B.b : ℝ) ^ 104 := by
  scl only [P.powerPage, P.pages_pos, P.pages_log, P.large]

lemma lower_log : logCard P.L.book.Lower ≤ (P.B.b : ℝ) ^ 610 := by
  rw [logCard_eq_log_fintype_card]
  change log (card (Mon P.L.Axis P.degree)) ≤ _
  scl only [P.cardAxis, P.degree_log, P.large, Mon.card_le P.L.Axis P.degree]

lemma xy_log : logCard P.L.XY ≤ (P.B.b : ℝ) ^ 10120 := by
  rw [logCard_eq_log_fintype_card, card_XY, Nat.cast_pow, log_pow]
  change ((card P.L.Lens * card P.V + card P.V * card P.B.Col : ℕ) : ℝ) * log P.B.n ≤ _
  scl only [P.cardLens, P.cardV, P.cardCol, P.valid.n_high, P.large]

lemma aux_log : logCard P.Aux ≤ P.B.r * (P.B.b : ℝ)^200 := by
  rw [logCard_prod]
  scl only [P.lower_log, P.xy_log, P.valid.r_eq, P.large]

lemma leaf_log : logCard P.L.Leaf ≤ (P.B.b : ℝ) ^ 10610 := by
  rw [logCard_prod, logCard_fun, logCard_fin, Nat.card_eq_fintype_card]
  change _ + (card P.L.Cell : ℝ) * log P.pages ≤ _
  scl only [P.lower_log, P.cardCell, P.pages_log, P.large]

lemma ports_log : 8 * logCard P.H ≤ (P.B.b : ℝ)^2000 := by
  rw [logCard_eq_log_fintype_card]
  change 8 * log (card P.deck.H) ≤ _
  scl only [P.works.card, P.pop, P.valid.n_high, P.cost_le, P.Aeq, P.large]

/-! ### Cost of drive representation -/

lemma rep_lower : (P.B.b : ℝ) ^ 105 ≤ log P.repCost := by
  scl unfold [repCost] only [P.large, P.pop, P.valid.n_low]

lemma rep_upper : log P.repCost ≤ (P.B.b : ℝ) ^ 107 := by
  scl unfold [repCost] only [P.large, P.pop, P.valid.n_high]

lemma rep_nat : 2 ≤ P.repCost := by
  scl only [P.rep_lower, P.large]

lemma drive_bill (m : ℕ) :
    P.cost * m * log ((P.B.n : ℝ) * P.repCost * P.A) ≤ P.allowance m / 16 := by
  scl unfold [allowance, price] only [P.pop, P.valid.n_high, P.rep_upper, P.rep_nat,
    P.Aeq, P.cost_le, P.large]

def variablesMat := (1 : Matrix P.B.Col P.B.Col _) ⊗ₖ AGL.symPoly P.s.ι P.s.d

open scoped MvPolynomialNorm

lemma variablesMat_degree (i j) : (P.variablesMat i j).totalDegree ≤ P.s.d := by
  simp [variablesMat, one_apply]
  split_ifs <;> simp [AGL.totalDegree_symPoly_le]

lemma variablesMat_norm (i j) : ‖P.variablesMat i j‖ ≤ exp ((P.B.b : ℝ)^3) := by
  simp [variablesMat, one_apply]
  split
  · refine (AGL.norm_symPoly_le _ _).trans ?_
    scl only [P.cardInputs, P.s.d_le, P.large]
  · rw [norm_zero]; exact exp_nonneg _

lemma complexity : SmallRep P.repCost P.rep := by
  constructor
  · rw [← Nat.card_eq_fintype_card, ← logCard_le_iff_le_exp]
    scl only [P.rep_lower, P.leaf_log, P.large]
  intro i j
  refine ⟨P.L.book.H P.variablesMat i j, ?_, ?_, fun g => ?_⟩
  · refine (P.L.book.totalDegree_H_le P.variablesMat_degree i j).trans ?_
    change P.degree * _ ≤ _
    scl only [P.degree_log, P.rep_lower, P.large, P.s.d_le]
  · rw [← MvPolynomial.norm_eq_sum]
    refine (P.L.book.norm_H_le (one_le_exp (by positivity)) P.variablesMat_norm i j).trans ?_
    rw [card_sum]
    change (((card P.L.Axis + card P.L.Cell : ℕ) + 1 : ℝ) * _) ^ P.degree ≤ _
    calc
      _ ≤ exp ((P.B.b : ℝ)^4) ^ P.degree := by
        apply pow_le_pow_left₀ (by positivity)
        scl only [P.large, P.cardAxis, P.cardCell]
      _ ≤ _ := by scl only [P.degree_pos, P.degree_log, P.rep_nat, P.rep_lower, P.large]
  · change (P.L.book.H P.variablesMat).map (MvPolynomial.aeval g.coord).toRingHom i j = _
    rw [Book.map_H, variablesMat, map_kronecker]
    simp [rep, AGL.map_symPoly]

/-! ### Tile, window and carry estimates -/

lemma tile_small (h : P.H) (i j) :
    ‖(P.tile h).val i j‖ ≤ exp ((P.B.b : ℝ)^8) ∧
      ‖(P.tile h)⁻¹.val i j‖ ≤ exp ((P.B.b : ℝ)^8) := by
  have ht (k) :
      ‖(P.deck.tile P.A h).coord k‖ ≤ exp ((P.B.b : ℝ)^4) := by
    rw [Int.norm_eq_abs]
    scl only [P.works.small P.A2 le_rfl h k, P.large, P.cost_le, P.Aeq]
  have ho : 1 ≤ exp ((P.B.b : ℝ)^4) := one_le_exp (by positivity)
  have up :
      ((card P.s.ι + 1) * exp ((P.B.b : ℝ)^4)) ^ P.s.d ≤ exp ((P.B.b : ℝ)^8) := by
    scl only [P.s.d_le, P.cardInputs, P.large]
  rw [tile, ← map_inv]
  exact ⟨(AGL.norm_sym_le ho ht i j).trans up, (AGL.norm_sym_inv_le ho ht i j).trans up⟩

lemma window_bounds :
    exp ((P.B.b : ℝ)^20) ≤ P.window ∧ (P.window : ℝ) ≤ exp ((P.B.b : ℝ)^21) := by
  scl unfold [window] only [P.valid.n_low, P.pop, P.large]

lemma gap_tame {z : ℤ} (hz : ‖z‖ ≤ P.B.U * exp ((P.B.b : ℝ)^40)) :
    3 * |(z : ℝ)| ≤ P.dust * P.B.n := by
  rw [← Int.norm_eq_abs]
  scl unfold [dust] only [hz, P.large, P.pop, P.valid.U_gap, NeZero.pos P.B.U]

lemma dot_step {I : Type} [Fintype I] {u v : I → ℤ} {a b : ℝ}
    (ha : ∀ i, ‖u i‖ ≤ a) (hb : ∀ i, ‖v i‖ ≤ b) :
    ‖u ⬝ᵥ v‖ ≤ card I * (a * b) := by
  suffices ∀ i, ‖u i * v i‖ ≤ a * b from
    (norm_sum_le_of_le _ (fun i _ => this i)).trans (by simp)
  exact fun i => (norm_mul_le ..).trans
    (mul_le_mul (ha i) (hb i) (norm_nonneg _) ((norm_nonneg _).trans (ha i)))

section
variable (d : P.Addr) (a : d.Arg) (b : Bool)

lemma coeff_small (r j) : ‖P.coeff d a b r j‖ ≤ P.B.U := by
  rw [Int.norm_eq_abs]
  simpa using Nat.cast_le (α := ℝ) |>.mpr (P.coeff_lt d a b r j).le

lemma dirX_small (i j) :
    ‖P.dirX d a b i j‖ ≤ card (P.B.I d.i) * ((P.B.U : ℝ) * 1) := by
  simp only [dirX, x, of_apply, select, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply dot_step (P.coeff_small d a b _)
  intro k; simp [atKey]; split <;> simp

lemma x_carry (h : P.H) (i j) :
    3 * |(P.baseChart.xStep (P.dirX d a b) h i j : ℝ)| ≤ P.dust * P.B.n := by
  apply P.gap_tame
  refine (dot_step (I := P.V) (P.dirX_small d a b i)
    (fun k => (P.tile_small h k j).1)).trans ?_
  scl only [P.cardV, P.cardI d.i, P.large]

lemma dirY_small (i j) : ‖P.dirY d b i j‖ ≤ 1 := by
  have he : ‖P.e i‖ ≤ 1 := by
    simpa [e] using norm_evalVec_le (a := (0 : P.s.ι → ℤ)) le_rfl (by simp) i
  cases b <;> simp [dirY, insertY] <;> split <;> simp [he]

lemma y_carry (h : P.H) (i j) :
    3 * |(P.baseChart.yStep (P.dirY d b) h i j : ℝ)| ≤ P.dust * P.window := by
  rw [← Int.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (dot_step (I := P.V) (fun k => (P.tile_small h i k).2)
    (fun k => P.dirY_small d b k j)) (by norm_num : (0 : ℝ) ≤ 3)).trans ?_
  scl unfold [dust] only [P.cardV, P.large, P.window_bounds.1]

lemma localY_small (h xy i j) : ‖P.localY h xy i j‖ ≤ exp ((P.B.b : ℝ)^25) := by
  have hl (k) : ‖P.baseChart.lo (xy,h) k j‖ ≤ P.window := by
    rw [Int.norm_eq_abs]
    simpa using! Nat.cast_le (α := ℝ) |>.mpr (P.baseChart.lo_lt (xy,h) k j).le
  refine (dot_step (I := P.V) (fun k => (P.tile_small h i k).1) hl).trans ?_
  scl only [P.cardV, P.large, P.window_bounds.2]

lemma aim_small (i j) : ‖P.aim d i j‖ ≤ exp ((P.B.b : ℝ)^25) := by
  have hx (i) : ‖P.s.x i‖ ≤ P.B.b := by
    simpa [Int.norm_eq_abs] using Nat.cast_le (α := ℝ) |>.mpr (P.s.x_le i)
  rw [aim, insertY, of_apply]
  split
  · refine (norm_evalVec_le (by exact_mod_cast NeZero.pos P.B.b) hx i).trans ?_
    change (P.B.b : ℝ) ^ P.s.d ≤ _
    scl only [P.large, P.s.d_le]
  · rw [norm_zero]; exact exp_nonneg _

lemma hits (y : P.L.YDir ℤ) (hy : ∀ i j, ‖y i j‖ ≤ exp ((P.B.b : ℝ)^25)) :
    P.Hits d.i d.k (P.coeff d a b) y := by
  intro r j w
  have hT (i) : ‖P.B.T d.i d.k w i‖ ≤ exp P.B.b := by
    rw [Int.norm_eq_abs]; exact P.valid.T_le ..
  have hM (i i' k) : ‖P.s.M d.i i i' k‖ ≤ exp P.B.b := by
    rw [Int.norm_eq_abs]; exact P.s.M_le ..
  have ha (i) :
      ‖P.arg d.i (P.coeff d a b r) (y.col j) i‖ ≤ P.B.U * exp ((P.B.b : ℝ)^30) := by
    simp only [arg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (dot_step (P.coeff_small d a b r) (fun k =>
      dot_step (I := P.V) (hM k i) (fun u => hy u j))).trans ?_
    scl only [P.cardI d.i, P.cardV, P.large]
  apply P.gap_tame
  refine (dot_step hT ha).trans ?_
  scl only [P.cardI d.i, P.large]

end

lemma waste_small : P.L.book.waste ≤ P.dust := by
  have h : card P.L.Cell * P.pages ≤ P.degree := by
    scl only [P.powerPage, P.cardCell, P.large]
  refine (P.L.book.waste_le P.degree_pos h).trans ?_
  change (card P.L.Cell * (P.pages : ℝ) * card P.L.Axis) / P.degree ≤ _
  scl unfold [dust] only [P.powerPage, P.pages_pos, P.cardCell, P.cardAxis, P.large]

lemma fee_small : P.fee ≤ P.rate / 2 := by
  scl unfold [dust, rate, fee] only [P.waste_small, P.cardCell, P.cardW, P.Aeq, P.large]

lemma tight_proven : P.Tight where
  hits d a := P.hits d a false _ (P.aim_small d)
  kick d a b h xy := P.hits d a b _ (P.localY_small h xy)
  x := P.x_carry
  y := P.y_carry
  xFee := by
    rw [card_prod]
    scl unfold [rate, dust] only [P.cardV, P.cardLens, P.fee_small, P.Aeq, P.large]
  yFee := by scl unfold [rate, dust] only [P.cardAxis, P.Aeq, P.large]
  fee := P.fee_small.trans (half_le_self P.rate_pos.le)

/-! ### Jet length -/

lemma token_big (z : ℂ) : ∀ᶠ m in atTop, ‖z‖ ≤ exp (token m) :=
  (tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))).eventually
    (eventually_ge_atTop _)

lemma grad_small :
    ∀ᶠ m in atTop, ∀ d, (P.grad d m).Small (token m) := by
  apply eventually_all.mpr
  intro d
  let f i := P.signal d ^ P.L.book.weight i
  filter_upwards [eventually_all.mpr fun i => token_big (f i),
    eventually_all.mpr fun i => token_big (f i)⁻¹] with m h h'
  exact ⟨MatSmall.diagonal (fun _ => h _), MatSmall.diagonal (fun _ => h' _)⟩

lemma y_small :
    ∀ᶠ m in atTop, ∀ d b,
      MatSmall (token m) (P.L.rawY (P.incrY m d b) (castZ[ℂ] (P.dirY d b))) := by
  rw [eventually_all]; intro d
  rw [eventually_all]; intro b
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    token_big (P.L.yBlock (castZ[ℂ] (P.dirY d b)) i j)] with m h
  exact MatSmall.route (fun _ => h) _

lemma std_small :
    ∀ᶠ m in atTop, ∀ b, MatSmall (token m) (P.std m b) := by
  rw [eventually_all]; intro b
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    token_big (P.rep (P.s.V.dR (AGL.shift (P.pulse b).1)) i j)] with m h
  rintro ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩
  simp only [std, Deck.ideal, of_apply]
  split
  · apply h
  · rw [norm_zero]; exact exp_nonneg _

def staticCost := logCard P.L.Reg + logCard P.L.XY + logCard P.H

lemma state_log (m : ℕ) [NeZero m] :
    logCard (P.State m) = P.staticCost + log m := by
  rw [logCard_prod, logCard_prod P.L.XY, logCard_prod P.H, logCard_fin, staticCost]
  ring

lemma timed : ∀ᶠ m in atTop, P.Timed m := by
  generic_point m =>
    have hg := event_here m P.grad_small
    have hs := event_here m P.std_small
    have hy := event_here m P.y_small
    have hm : 0 < m := event_here m (eventually_gt_atTop 0)
    have : NeZero m := ⟨hm.ne'⟩
    refine ⟨P.tight_proven, P.aux_log, P.ports_log, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hg, hs, hy⟩
    · scl -generic unfold [rate] only [P.large, P.Aeq]
    · scl only
    · rw [← logCard_eq_log_fintype_card, P.state_log]
      scl unfold [token] only
    · rw [P.state_log]
      scl unfold [price] only [P.large]
    · scl -generic unfold [allowance, price] only [P.large]
    · scl unfold [price] only [P.large]
    · scl -generic unfold [price] only [P.large, P.Aeq]

lemma issues : P.CanIssue :=
  ⟨P.timed, P.drive_bill, P.rep_nat, P.complexity⟩

end Config

open Probe Instructions Filter

/-- Construct column instructions from a hypothetical lift,
contradicting the column obstruction. -/
public theorem NoLift.assemblyStep (stop : NoColumn) : NoLift := by
  have big : ∀ᶠ s : ℕ in atTop, Real.exp 1000 ≤ s :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [stop, big] with s stop hb
  intro B he v S κ ha pad href hs
  have large : Real.exp 1000 ≤ B.b := by
    rw [← he] at hb
    exact hb.trans (Nat.cast_le.mpr ((Nat.le_self_pow (by decide) _).trans v.b_low))
  have hn : 2 ≤ B.n := v.m_low.trans (v.m_lt_U.trans v.U_lt_n).le
  obtain ⟨cost,hcost,hdeck⟩ := S.decks
  let A := B.b ^ 5000
  have hA : 2 ≤ A := by scl unfold [A] only [large]
  obtain ⟨deck,works⟩ := hdeck hn hA
  let P : Config := ⟨B,v,large,S,κ,ha,pad,href,hs,A,rfl,hA,cost,hcost,deck,works,_,rfl⟩
  obtain ⟨_, ⟨C,hC⟩, bad⟩ :=
    (P.issues.frequent.and_eventually (stop P.B he.symm P.valid P.s.β P.wtMax)).exists
  exact bad C hC

end OAI.NumberTheory.Transcendence.Exponential.Lift
