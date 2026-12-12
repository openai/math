module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.PairCalculus

/-!
# Routed shears

The bounds of *Arithmetic estimates* G.2 ("Shears and comparison") on displacement
into/out of the comparator outputs.
(Compare PeriodBounds.Entropy Flag, in turn over PeriodRelations.)

Test one interaction at a time. Duplicate the auxiliary wire: place one
copy on each side of the grading, using one copy to test shears concerning
the lower output, the other copy to test the higher. Duplicating lets us
express both sides of the grading in one fixed setup, and invoke the
pile law for grading. We do the exercise at generator level:
control the displacement even for the exponential of any matrix
of lifts of a specific form (the extra flexibility will help
with bounds where distinct slots are tested).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Router
open Filter Matrix NormedSpace
open scoped Matrix.Norms.Frobenius Topology

section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private lemma euler (a : Matrix ι ι ℂ) :
    Tendsto (fun n : ℕ => (1 + (n : ℝ)⁻¹ • a)^n) atTop (𝓝 (exp a)) :=
  lie_product (c := fun s => 1 + s • a)
    (by simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add 1)
    (by simp)

private lemma staircase (a : Matrix ι ι ℂ) (b : Matrix ι κ ℂ) (c : Matrix κ κ ℂ) :
    ∃ d, exp (fromBlocks a b 0 c) = fromBlocks (exp a) d 0 (exp c) := by
  let g := fromBlocks a b 0 c
  let f (p : Matrix ι ι ℂ × Matrix κ κ ℂ × Matrix (ι⊕κ) (ι⊕κ) ℂ) :=
    fromBlocks p.1 p.2.2.toBlocks₁₂ 0 p.2.1
  have ct : Continuous f := continuous_fst.matrix_fromBlocks
    (continuous_snd.snd.matrix_submatrix ..) continuous_const continuous_snd.fst
  refine ⟨_, tendsto_nhds_unique_of_eventuallyEq (euler g) ((ct.tendsto _).comp
    ((euler a).prodMk_nhds ((euler c).prodMk_nhds (euler g)))) ?_⟩
  refine .of_forall fun n => ?_
  have h (r : ℝ) (k : ℕ) :
      ∃ D, (1 + r • g)^k = fromBlocks ((1 + r • a)^k) D 0 ((1 + r • c)^k) := by
    induction k with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨D,e⟩ := ih
      have e' : 1 + r • g = fromBlocks (1 + r • a) (r • b) 0 (1 + r • c) := by
        rw [← fromBlocks_one, fromBlocks_smul, fromBlocks_add]; simp
      rw [pow_succ, pow_succ, pow_succ, e, e', fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      exact ⟨_,rfl⟩
  obtain ⟨D,e⟩ := h (n:ℝ)⁻¹ n
  simp [f,e]

variable [Digit] {A : Arena} {t : Therm}

def pulse (x : ComplexState A t ι) (g : Matrix ι ι ℂ) := sway x (exp g)

lemma pulse_single (f : ι → ComplexState A t Unit) {i j} (hne : i ≠ j) (z : ℂ)
    [StateLaws] [A.FlagInterpolation] [A.Fold] :
    pulse (StateSpace.cfamily f) (single i j z) = move (f i) (f j) z := by
  rw [pulse, shear_exp hne, family_move _ hne]

variable [StateLaws] [A.FlagInterpolation] [A.Fold]

lemma pulse_add {g h : Matrix ι ι ℂ} (hc : Commute g h) (x : ComplexState A t ι) :
    pulse x (g + h) ≤ pulse x g + pulse x h := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Matrix ι ι ℂ)
  rw [pulse, show exp (g+h) = exp g * exp h from exp_add_of_commute hc]
  exact sway_mul (vet_exp _) (vet_exp _)

lemma pulse_semiconj {g u v : Matrix ι ι ℂ} (x : ComplexState A t ι)
    (hg : g.det ≠ 0) (e : SemiconjBy g u v) :
    pulse (x.wire g) v = pulse x u := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Matrix ι ι ℂ)
  exact sway_semiconj e.exp_right hg (vet_exp _) (vet_exp _) x

lemma pulse_grade (x : ComplexState A t (ι ⊕ κ))
    (a : Matrix ι ι ℂ) (b : Matrix ι κ ℂ) (c : Matrix κ κ ℂ) :
    pulse x.cgradeQ a ≤ pulse x (fromBlocks a b 0 c) ∧
    pulse x.cgradeK c ≤ pulse x (fromBlocks a b 0 c) := by
  obtain ⟨d,e⟩ := staircase a b c
  have h := StateSpace.sq_cgrade (x.wire (fromBlocks (exp a) d 0 (exp c))) x
  rw [StateSpace.cgradeQ_wire (vet_exp _) (vet_exp _), StateSpace.cgradeK_wire (vet_exp _) (vet_exp _)] at h
  unfold pulse; rw [e]
  exact ⟨le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans h) dist_nonneg,
    le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans h) dist_nonneg⟩

end
/-! ## The four slots -/

abbrev Row := Bool × Unit
abbrev Quad := Row ⊕ Row

abbrev here : Row := (false, ())
abbrev there : Row := (true, ())

abbrev west : Quad := .inl here
abbrev east : Quad := .inr here
abbrev north : Quad := .inl there
abbrev south : Quad := .inr there

def braid : Matrix Quad Quad ℂ := 1 + single east west 1

lemma vet_braid : braid.det ≠ 0 := by
  rw [braid, ← shear_exp (by decide)]
  exact vet_exp _

variable [Digit] {A : Arena} {t : Therm}

local notation "N" => ComplexState A t Unit

def order (a b c : N) : Quad → N
  | .inl i => pick a c i.1
  | .inr i => pick b c i.1

def stage (a b c : N) := StateSpace.cfamily (order a b c)

private abbrev cell : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ :=
  fromBlocks 1 0 1 1

private abbrev sw := Equiv.prodSumDistrib Bool Unit Unit

omit [Digit] in
private lemma braid_eq :
    braid = reindex sw sw ((blockDiagonal (pick cell 1)).submatrix Prod.swap Prod.swap) := by
  ext (⟨_|_,⟨⟩⟩ | ⟨_|_,⟨⟩⟩) (⟨_|_,⟨⟩⟩ | ⟨_|_,⟨⟩⟩) : 2 <;>
    simp [braid,east,west,here,cell,sw,reindex_apply,pick,blockDiagonal_apply]

def row (a b : N) : ComplexState A t Row := StateSpace.cfamily fun i => pick a b i.1

variable [StateLaws] [A.FlagInterpolation] [A.Fold]

private lemma row_eq (a b : N) : row a b = StateSpace.cpile (pick a b) := by
  apply StateSpace.address_injective
  simp [row, StateSpace.address_cfamily, StateSpace.address_cpile, Row,Fintype.prod_prod_type]

private lemma stage_eq (a b c : N) :
    stage a b c = (StateSpace.cpile (pick (a.ctensor b) (c.ctensor c))).creindex sw := by
  apply StateSpace.address_injective
  simp [stage, StateSpace.address_cfamily, StateSpace.address_creindex, StateSpace.address_cpile,
    StateSpace.address_ctensor, sw, order, pick, Fintype.prod_sum_type, Row,Fintype.prod_prod_type]
  exact mul_mul_mul_comm ..

private lemma cell_grades (a b : N) :
    ((a.ctensor b).wire cell).cgradeQ = a.lowOut b ∧
    ((a.ctensor b).wire cell).cgradeK = a.highOut b := by
  have eq : cell⁻¹ = fromBlocks 1 0 (-1) 1 := by
    apply inv_eq_right_inv
    simp [cell,fromBlocks_multiply]
  rw [StateSpace.wire_eq_label, eq]
  simpa [fromBlocks_transpose] using StateSpace.csection_out a b 0

lemma grades (a b c : N) :
    ((stage a b c).wire braid).cgradeQ = row (a.lowOut b) c ∧
    ((stage a b c).wire braid).cgradeK = row (a.highOut b) c := by
  have hv := vet_braid
  rw [braid_eq, det_reindex_self] at hv
  rw [stage_eq, braid_eq, StateSpace.wire_creindex hv, StateSpace.wire_cpile, StateSpace.cgradeQ_cpile, StateSpace.cgradeK_cpile,
    row_eq, row_eq]
  · constructor <;> congr 1 <;> funext i <;> cases i <;>
      simp [pick,cell_grades,StateSpace.wire_one,StateSpace.cgradeQ_ctensor,StateSpace.cgradeK_ctensor]
  · simp [pick,cell]

/-! ## Shear routing -/

/-- An interaction with the auxiliary input (north or south).
`p`, `q` are generators for the two tested outgoing shears,
`r`, `s` incoming. (Upper wire shears are outgoing for labels.) -/
def gate (i : Quad) (p q r s : ℂ) : Matrix Quad Quad ℂ :=
  (single west i p + single i west r) + (single east i q + single i east s)

def link (p r : ℂ) : Matrix Row Row ℂ :=
  single here there p + single there here r

omit [Digit] [StateLaws] in
lemma north_gate (p r s : ℂ) :
    SemiconjBy braid (gate north p (-p) r s)
      (fromBlocks (link p (r-s)) (single there here s) 0 0) := by
  unfold SemiconjBy
  rw [braid, add_mul, mul_add, one_mul, mul_one]
  ext (i|i) (j|j) : 2 <;>
    simp [gate, north, link, west, east, single_apply, mul_apply, ite_and, here, there]
  all_goals rcases i with ⟨_|_,⟨⟩⟩ <;> rcases j with ⟨_|_,⟨⟩⟩ <;> simp

omit [Digit] [StateLaws] in
lemma south_gate (p q s : ℂ) :
    SemiconjBy braid (gate south p q s s)
      (fromBlocks 0 (single here there p) 0 (link (p+q) s)) := by
  unfold SemiconjBy
  rw [braid, add_mul, mul_add, one_mul, mul_one]
  ext (i|i) (j|j) : 2 <;>
    simp [gate, south, link, west, east, single_apply, mul_apply, ite_and, here, there]
  all_goals rcases i with ⟨_|_,⟨⟩⟩ <;> rcases j with ⟨_|_,⟨⟩⟩ <;> simp
  exact add_comm q p

lemma north_grade (a b c : N) (p r s : ℂ) :
    pulse (row (a.lowOut b) c) (link p (r-s)) ≤
      pulse (stage a b c) (gate north p (-p) r s) := by
  rw [← pulse_semiconj _ vet_braid (north_gate ..), ← (grades a b c).1]
  exact (pulse_grade ..).1

lemma south_grade (a b c : N) (p q s : ℂ) :
    pulse (row (a.highOut b) c) (link (p+q) s) ≤
      pulse (stage a b c) (gate south p q s s) := by
  rw [← pulse_semiconj _ vet_braid (south_gate ..), ← (grades a b c).2]
  exact (pulse_grade ..).2

lemma out (a c : N) (z : ℂ) : pulse (row a c) (link z 0) = move a c z := by
  simpa only [link, single_zero, add_zero] using!
    pulse_single (fun i : Row => pick a c i.1) (by decide : here ≠ there) z

lemma into (a c : N) (z : ℂ) : pulse (row a c) (link 0 z) = move c a z := by
  simpa only [link, single_zero, zero_add] using!
    pulse_single (fun i : Row => pick a c i.1) (by decide : there ≠ here) z

lemma outgoing (a b c : N) (i) (hi : i = north ∨ i = south) (p q : ℂ) :
    pulse (stage a b c) (gate i p q 0 0) ≤ move a c p + move b c q := by
  have hi₁ : i ≠ west := by rcases hi with rfl | rfl <;> decide
  have hi₂ : i ≠ east := by rcases hi with rfl | rfl <;> decide
  simp only [gate, single_zero, add_zero]
  refine (pulse_add (by simp [Commute, SemiconjBy, hi₁, hi₂]) _).trans ?_
  rw [stage, pulse_single _ hi₁.symm, pulse_single _ hi₂.symm]
  rcases hi with rfl | rfl <;> exact le_rfl

lemma incoming (a b c : N) (i) (hi : i = north ∨ i = south) (r s : ℂ) :
    pulse (stage a b c) (gate i 0 0 r s) ≤ move c a r + move c b s := by
  have hi₁ : i ≠ west := by rcases hi with rfl | rfl <;> decide
  have hi₂ : i ≠ east := by rcases hi with rfl | rfl <;> decide
  simp only [gate, single_zero, zero_add]
  refine (pulse_add (by simp [Commute, SemiconjBy, hi₁.symm, hi₂.symm]) _).trans ?_
  rw [stage, pulse_single _ hi₁, pulse_single _ hi₂]
  rcases hi with rfl | rfl <;> exact le_rfl

lemma move_neg (a b : N) (z : ℂ) : move a b (-z) = move a b z := by
  rw [move, ← (StateSpace.isometry_wire (vet_upper z)).dist_eq,
    ← StateSpace.wire_mul (vet_upper _) (vet_upper _), ← upper_add, add_neg_cancel,
    upper_zero, StateSpace.wire_one, dist_comm]
  rfl

theorem move_out (a b c : N) (z : ℂ) :
    MinSum (move a c z) (move b c z) (move (a.highOut b) c z) (move (a.lowOut b) c z) := by
  have h p q := (south_grade a b c p q 0).trans (outgoing _ _ _ _ (.inr rfl) _ _)
  refine ⟨le_min (by simpa [out,move_zero] using h z 0)
    (by simpa [out,move_zero] using h 0 z), ?_⟩
  simpa [out,move_neg] using
    (north_grade a b c z 0 0).trans (outgoing _ _ _ _ (.inl rfl) _ _)

theorem move_in (a b c : N) (z : ℂ) :
    MinSum (move c a z) (move c b z) (move c (a.lowOut b) z) (move c (a.highOut b) z) := by
  have h r s := north_grade a b c 0 r s
  simp only [neg_zero, into] at h
  have h' r s := (h r s).trans (incoming _ _ _ _ (.inl rfl) _ _)
  refine ⟨le_min (by simpa [move_zero] using h' z 0)
    (by simpa [move_zero,move_neg] using h' 0 z), ?_⟩
  simpa [into] using (south_grade a b c 0 0 z).trans (incoming _ _ _ _ (.inr rfl) _ _)

/-!
Test mixed gates with q = -p and r = s. On one side of grading these
induce a pure outgoing shear; separately (with the other choice of
auxiliary copy) a pure incoming shear.

This lets us handle distinct-slot shear bounds:
if the auxiliary node coincides with one input, choose r so that the gate
block on those two identical slots is skew. It costs zero; now charge the
remaining block by the shear bounds **between** the two inputs.
These two blocks/generators need not commute; hence use of `OrbitDisplacementBound`.
-/

open scoped ComplexConjugate

variable {a b c : ComplexState A t Unit} {B : ℝ}

lemma skew_gate {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → N} {i j : ι}
    (hne : i ≠ j) (h : (f i).Maxwell) (e : f j = f i) (z : ℂ) :
    OrbitDisplacementBound (StateSpace.cfamily f) (single i j z + single j i (-conj z)) 0 := by
  obtain ⟨r, hi, hj⟩ := two_slot f hne
  let u := single false true z + single true false (-conj z)
  have s : OrbitDisplacementBound (pair (f i) (f j)) u 0 := by
    rw [e]
    exact equal_skew h (by ext (_|_) (_|_) : 2 <;> simp [u,Matrix.star_apply])
  simpa [u,Slot.lin_single,hi,hj] using r.thrust s

private lemma cross_grade (hB : 0 ≤ B)
    (hg : ∀ i, i = north ∨ i = south → ∀ p : ℂ,
      ∃ r : ℂ, (r = -conj p ∨ r = conj p) ∧
       OrbitDisplacementBound (stage a b c) (gate i p (-p) r r) (2 * B * ‖p‖)) :
    ShearBound (a.lowOut b) c (2 * B) ∧ ShearBound c (a.highOut b) (2 * B) := by
  refine ⟨⟨by positivity, fun z => ?_⟩, ⟨by positivity, fun z => ?_⟩⟩
  · obtain ⟨r, _, h⟩ := hg _ (.inl rfl) z
    have g := north_grade a b c z r r
    rw [sub_self, out] at g
    exact g.trans (by simpa using! h 1)
  · obtain ⟨r, e, h⟩ := hg _ (.inr rfl) (conj z)
    have g := south_grade a b c (conj z) (-(conj z)) r
    rw [add_neg_cancel, into] at g
    simp at e
    rw [← move, show move c (a.highOut b) z = move c (a.highOut b) r by
      rcases e with e|e <;> simp [e, move_neg]]
    exact g.trans (by simpa using! h 1)

theorem left_cross (ha : a.Maxwell) (h : ShearBound a b B) (h' : ShearBound b a B) :
    ShearBound (a.lowOut b) a (2 * B) ∧ ShearBound a (a.highOut b) (2 * B) := by
  refine cross_grade h.1 fun i hi p => ⟨_, .inl rfl, ?_⟩
  have hi₁ : i ≠ west := by rcases hi with rfl | rfl <;> decide
  have hi₂ : i ≠ east := by rcases hi with rfl | rfl <;> decide
  have e : order a b a i = a := by rcases hi with rfl | rfl <;> rfl
  simp only [stage, gate]
  refine ((skew_gate (f := order a b a) hi₁.symm ha e p).add
    ((thrust_entry (B := B) hi₂.symm (by rw [e]; exact h') _).add
    (thrust_entry (B := B) hi₂ (by rw [e]; exact h) _))).mono ?_
  simp [add_mul,_root_.two_mul]

theorem right_cross (hb : b.Maxwell) (h : ShearBound a b B) (h' : ShearBound b a B) :
    ShearBound (a.lowOut b) b (2 * B) ∧ ShearBound b (a.highOut b) (2 * B) := by
  refine cross_grade h.1 fun i hi p => ⟨_, .inr rfl, ?_⟩
  have hi₁ : i ≠ west := by rcases hi with rfl | rfl <;> decide
  have hi₂ : i ≠ east := by rcases hi with rfl | rfl <;> decide
  have e : order a b b i = b := by rcases hi with rfl | rfl <;> rfl
  have sk := skew_gate (f := order a b b) hi₂.symm hb e (-p)
  rw [_root_.map_neg, neg_neg] at sk
  simp only [stage, gate]
  refine (((thrust_entry (f := order a b b) (B := B) hi₁.symm (by rw [e]; exact h) _).add
    (thrust_entry (B := B) hi₁ (by rw [e]; exact h') _)).add sk).mono ?_
  simp [add_mul,_root_.two_mul]

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Router
