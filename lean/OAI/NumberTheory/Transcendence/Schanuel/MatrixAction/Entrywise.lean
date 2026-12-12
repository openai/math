module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.LocalBound

/-!
# Displacement bounds from a thermal transvection estimate

Fix switchable label state x at l, hot ququart at u and cold bit
at l. By switchability we may conjugate by a cold diagonal depending
on the labels for free. Thus the thermal estimate on one real elementary
joint gate gives complex label-dependent gates (sum two phases). Route
through a third hot basis state and the other cold basis state to obtain
the gate on any two hot states and one cold state, then replicate across
spectators. Finally use constant hot diagonal conjugations (free) to
synthesize independently-weighted blocks.

For a gate parameter of size exp(−a k) we can always start the
commutator from parameters of size exp(−a k / 2), and only need
boundedly many factors; hence a bound exp(−a/(2 C)) times a constant,
uniform in number of labels and blocks.

Cf. §F2, §F3 MH.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Entrywise

open ComplexGL Circuit Filter Topology

private abbrev Bit := Fin 2

variable {Q : Type} [Fintype Q] [DecidableEq Q]

private def rot (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

/-- Any coefficient in the disk of radius two as a sum of two phases. -/
private lemma split_phase (z : ℂ) (hz : ‖z‖ ≤ 2) :
    ∃ a b, z = rot a + rot b := by
  let t := Real.arccos (‖z‖ / 2)
  refine ⟨t + z.arg, -t + z.arg, ?_⟩
  have ht : Real.cos t = ‖z‖ / 2 :=
    Real.cos_arccos (by linarith [norm_nonneg z]) (by linarith)
  have hc : rot t + rot (-t) = ‖z‖ := by
    rw [rot, rot, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
      Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ht]
    push_cast
    ring
  simp only [rot, Complex.ofReal_add, add_mul, Complex.exp_add]
  unfold rot at hc
  rw [← add_mul, hc, Complex.norm_mul_exp_arg_mul_I]

private def tick (i : Bit) (t : ℝ) (j : Bit) : ℂˣ :=
  Units.mk0 (rot (if j = i then t/2 else -(t/2))) (Complex.exp_ne_zero _)

private lemma tick_det (i : Bit) (t : ℝ) : tick i t 0 * tick i t 1 = 1 := by
  fin_cases i <;> ext <;> simp [tick, rot, ← Complex.exp_add]

private lemma tick_unit (i : Bit) (t : ℝ) (j : Bit) :
    ‖(tick i t j : ℂ)‖ = 1 := by simp [tick, rot, Complex.norm_exp]

private lemma tick_ratio {i j : Bit} (h : i ≠ j) (t : ℝ) :
    (tick i t i : ℂ) / tick i t j = rot t := by
  simp only [tick, ite_true, Units.val_mk0, ite_eq_right h.symm, rot, ← Complex.exp_sub]
  push_cast
  ring_nf

lemma via {i j k : Q} (h : i ≠ j) (p : i ≠ k) (q : k ≠ j) (a b : ℂ) :
    additive h (a * b) =
      additive p a * additive q b * (additive p a)⁻¹ * (additive q b)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
  apply Units.ext
  simp only [Units.val_mul, additive_val, Matrix.transvection]
  simp [add_mul, mul_add,
    Matrix.single_mul_single_of_ne _ _ _ _ q.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ h.symm]
  abel

section block

variable {R : Type} [Fintype R] [DecidableEq R]

omit [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] in
private lemma front {p q : Q} (h : p ≠ q) (i j : R) :
    (p,i) ≠ (q,j) := fun e => h (congrArg Prod.fst e)

omit [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] in
private lemma back {i j : R} (h : i ≠ j) (p : Q) :
    (p,i) ≠ (p,j) := fun e => h (congrArg Prod.snd e)

private lemma isolate {i j : R} (h : i ≠ j) (p : Q) (w : ℂ) :
    block (fun q => additive h (if q = p then w else 0)) =
      additive (back h p) w := by
  ext ⟨a,c⟩ ⟨b,d⟩
  by_cases hab : a = b
  · subst b
    by_cases ha : a = p
    · subst a
      simp [Matrix.transvection, Matrix.single, Matrix.one_apply]
    · simp [Matrix.transvection, Matrix.single, Matrix.one_apply, ha, Ne.symm ha]
  · by_cases ha : a = p
    · subst a
      simp [Matrix.transvection, Matrix.single, hab]
    · simp [Matrix.transvection, Matrix.single, hab, Ne.symm ha]

private lemma dup {i j : R} (h : i ≠ j) (w : ℂ) :
    (1 : ComplexGL Bit).kronecker (additive h w) =
      additive (back h (0:Bit)) w * additive (back h (1:Bit)) w := by
  rw [← block_const, ← isolate h, ← isolate h, ← map_mul]
  congr 1
  funext i
  fin_cases i <;> simp

private lemma dup' {p q : Q} (h : p ≠ q) (w : ℂ) :
    (additive h w).kronecker (1 : ComplexGL Bit) =
      additive (front h (0:Bit) 0) w * additive (front h (1:Bit) 1) w := by
  have e : (additive h w).kronecker (1 : ComplexGL Bit) =
      wire (Equiv.prodComm ..) ((1 : ComplexGL Bit).kronecker (additive h w)) := by
    ext
    rw [wire_apply, kron_apply, kron_apply, mul_comm]
    rfl
  rw [e, dup, map_mul, wire_additive, wire_additive]
  rfl

end block

variable {A : StateSpace} {k C : ℝ} (T : MatrixAction A k C)
  {X : Type} [Alphabet X] {x : A X} {l u : ℝ}
  (hl : |l| ≤ 2) (hu : |u| ≤ 2) (hx : Switchable x l id)

private abbrev booth (x : A X) (l u : ℝ) :=
  T.pad Bit (T.screen Quart x u) l

include hl hu hx

private lemma both_phase {a : ℝ} (ha : 0 ≤ a) {p q : Quart} (hp : p ≠ q)
    {i j : Bit} (hi : i ≠ j) (t : X → ℝ) :
    T.cost (booth T x l u)
      (fun z => additive (front hp i j) (rot (t z) * Real.exp (-a * k))) ≤
      C * Real.exp (-a / C) := by
  let D := fun z => (1 : ComplexGL Quart).kronecker (diag (tick i (t z)))
  have hD : T.cost (booth T x l u) D = 0 := by
    unfold D booth
    rw [T.cost_pad_right]
    exact bill_diag_bit T hx _ (fun _ => tick_det ..) (fun _ _ => tick_unit ..)
  have hc := T.cost_conj (booth T x l u) D
    (fun _ => additive (front hp i j) (Real.exp (-a * k))) hD
  refine le_trans (le_of_eq (Eq.trans ?_ hc)) (T.thermal x hu hl ha hp hi)
  congr 1
  funext z
  simp only [D, Pi.mul_apply, Pi.inv_apply]
  rw [← diag.map_one, diag_kron, diag_additive]
  simp only [Pi.one_apply, one_mul, tick_ratio hi]

private lemma both {a : ℝ} (ha : 0 ≤ a) {p q : Quart} (hp : p ≠ q)
    {i j : Bit} (hi : i ≠ j) (w : X → ℂ) (hw : ∀ z, ‖w z‖ ≤ 2) :
    T.cost (booth T x l u)
      (fun z => additive (front hp i j) (w z * Real.exp (-a * k))) ≤
      2 * C * Real.exp (-a / C) := by
  choose t v he using fun z => split_phase _ (hw z)
  have h₁ := both_phase T hl hu hx ha hp hi
  have h₂ := (T.cost_mul ..).trans (add_le_add (h₁ t) (h₁ v))
  refine le_trans (le_of_eq ?_) (h₂.trans_eq (by ring))
  congr 1
  funext z
  rw [he, add_mul, additive_add, Pi.mul_apply]

private lemma half {a : ℝ} (ha : 0 ≤ a) {p q : Quart} (hp : p ≠ q)
    (i : Bit) (w : X → ℂ) (hw : ∀ z, ‖w z‖ ≤ 2) :
    T.cost (booth T x l u)
      (fun z => additive (front hp i i) (w z * Real.exp (-a * k))) ≤
      8 * C * Real.exp (-a / (2*C)) := by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨r, hpr, hrq⟩ := (show ∀ p q : Quart, ∃ r, p ≠ r ∧ r ≠ q by decide) p q
  have h₁ := both T hl hu hx (show 0 ≤ a / 2 by positivity) hpr hj.symm w hw
  have h₂ := both T hl hu hx (show 0 ≤ a / 2 by positivity) hrq hj (fun _ => 1) (by simp)
  have inv (g : X → ComplexGL (Quart × Bit)) {R} (h : T.cost (booth T x l u) g ≤ R) :
      T.cost (booth T x l u) g⁻¹ ≤ R := by rwa [cost_inv]
  have ha' := (T.cost_mul ..).trans (add_le_add h₁ h₂)
  have hb' := (T.cost_mul ..).trans (add_le_add ha' (inv _ h₁))
  have hc' := (T.cost_mul ..).trans (add_le_add hb' (inv _ h₂))
  refine le_trans (le_of_eq ?_) (hc'.trans_eq ?_)
  · congr 1
    funext z
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [← via (front hp i i), one_mul, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    ring_nf
  · ring_nf

private lemma quart {a : ℝ} (ha : 0 ≤ a) {p q : Quart} (hp : p ≠ q)
    (w : X → ℂ) (hw : ∀ z, ‖w z‖ ≤ 2) :
    T.bill x u (fun z => additive hp (w z * Real.exp (-a * k))) ≤
      16 * C * Real.exp (-a / (2*C)) := by
  have h (i) := half T hl hu hx ha hp i w hw
  rw [← cost_screen, ← T.cost_pad_left Bit _ l]
  have hd := (T.cost_mul ..).trans (add_le_add (h 0) (h 1))
  refine le_trans (le_of_eq ?_) (hd.trans_eq (by ring))
  unfold booth
  congr 1
  funext z
  rw [dup', Pi.mul_apply]

private lemma bit {a : ℝ} (ha : 0 ≤ a) {i j : Bit} (h : i ≠ j)
    (w : X → ℂ) (hw : ∀ z, ‖w z‖ ≤ 2) :
    T.bill x u (fun z => additive h (w z * Real.exp (-a * k))) ≤
      32 * C * Real.exp (-a / (2*C)) := by
  have hq (i) := quart T hl hu hx ha (back h i) w hw
  rw [← T.bill_right Bit]
  have hd := (T.bill_mul ..).trans (add_le_add (hq 0) (hq 1))
  refine le_trans (le_of_eq ?_) (hd.trans_eq (by ring))
  congr 1
  funext z
  rw [dup, Pi.mul_apply]

variable [Alphabet Q]

private lemma bit_phase {a : ℝ} (ha : 0 ≤ a) {i j : Bit} (h : i ≠ j)
    (δ : X → ℂ) (hδ : ∀ z, ‖δ z‖ ≤ Real.exp (-a * k)) (t : Q → ℝ) :
    T.bill x u (fun z => block (fun q => additive h (rot (t q) * δ z))) ≤
      32 * C * Real.exp (-a / (2*C)) := by
  let D := fun q => diag (tick i (t q))
  have hD : Uni (block D) := Uni.block (fun _ => Uni.diag (tick_unit _ _))
  let w := fun z => δ z / Real.exp (-a * k)
  have hw (z) : ‖w z‖ ≤ 2 := by
    unfold w
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact le_trans ((div_le_one (Real.exp_pos _)).mpr (hδ z)) (by norm_num)
  have hc := bit T hl hu hx ha h w hw
  rw [← T.bill_right Q, ← T.bill_const_conj _ _ _ hD] at hc
  refine le_trans (le_of_eq ?_) hc
  congr 1
  funext z
  rw [← block_const, ← block.map_mul, ← block.map_inv, ← block.map_mul]
  congr 1
  funext q
  simp only [D, Pi.mul_apply, Pi.inv_apply, diag_additive, tick_ratio h, w]
  rw [div_mul_cancel₀ _ (by exact_mod_cast (Real.exp_pos _).ne')]

/-- Block phases with independent coefficients times a common weight. -/
theorem block_bill {a : ℝ} (ha : 0 ≤ a) {i j : Fin 2} (h : i ≠ j)
    (δ : X → ℂ) (hδ : ∀ z, ‖δ z‖ ≤ Real.exp (-a * k))
    (w : Q → ℂ) (hw : ∀ q, ‖w q‖ ≤ 2) :
    T.bill x u (fun z => block (fun q => additive h (w q * δ z))) ≤
      64 * C * Real.exp (-a / (2*C)) := by
  choose t v he using fun q => split_phase _ (hw q)
  have hb := bit_phase (Q := Q) T hl hu hx ha h δ hδ
  have hd := (T.bill_mul ..).trans (add_le_add (hb t) (hb v))
  refine le_trans (le_of_eq ?_) (hd.trans_eq (by ring))
  congr 1
  funext z
  rw [Pi.mul_apply, ← block.map_mul]
  congr 1
  funext q
  rw [he, add_mul, additive_add, Pi.mul_apply]

theorem entry_bill {a : ℝ} (ha : 0 ≤ a) {i j : Q} (h : i ≠ j)
    (δ : X → ℂ) (hδ : ∀ z, ‖δ z‖ ≤ Real.exp (-a * k)) :
    T.bill x u (fun z => additive h (δ z)) ≤ 64 * C * Real.exp (-a / (2*C)) := by
  obtain ⟨_ | n, hn⟩ := Alphabet.card (X := Q)
  · rw [Nat.card_eq_fintype_card, pow_zero] at hn
    exact (h ((Fintype.card_le_one_iff_subsingleton.mp hn.le).allEq i j)).elim
  rw [Nat.card_eq_fintype_card, pow_succ] at hn
  let e : Q ≃ Fin (2^n) × Fin 2 := Fintype.equivOfCardEq (by simp [hn])
  obtain ⟨⟨p,c⟩,he⟩ : ∃ v, e i = v := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ := exists_ne c
  let f := e.trans (Equiv.swap (e j) (p,d))
  have hi : f i = (p,c) :=
    (Equiv.swap_apply_of_ne_of_ne (e.injective.ne h)
      (by rw [he]; exact back hd.symm p)).trans he
  have hj : f j = (p,d) := Equiv.swap_apply_left ..
  rw [← T.bill_wire f]
  refine le_trans (le_of_eq ?_) (block_bill T hl hu hx ha hd.symm δ hδ
    (fun q => if q = p then 1 else 0) (by intro q; split <;> norm_num))
  congr 1
  funext z
  rw [wire_additive]
  simp only [hi, hj, ite_mul, one_mul, zero_mul]
  exact (isolate hd.symm p _).symm

theorem soft : Soft (Q := Q) (T.bill x u) := by
  intro r i j h
  refine tendsto_order.mpr
    ⟨fun b hb => .of_forall fun _ => hb.trans_le (bill_nonneg ..), ?_⟩
  intro b hb
  have ht : Tendsto (fun a => 64 * C * Real.exp (-a / (2*C))) atTop (𝓝 0) := by
    have hc : 0 < C := zero_lt_one.trans_le T.one_le_C
    simpa [Function.comp_def] using
      (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.atBot_div_const (show 0 < 2*C by positivity))).const_mul (64*C)
  obtain ⟨a, ha, he⟩ := ((eventually_ge_atTop 0).and (ht.eventually (gt_mem_nhds hb))).exists
  have : ∀ᶠ c in 𝓝 (0:ℂ), ∀ z, ‖c * r z‖ ≤ Real.exp (-a * k) := by
    have : Finite X := Alphabet.finite
    refine eventually_all.mpr (fun z => ?_)
    have hn : Tendsto (fun c => ‖c * r z‖) (𝓝 (0:ℂ)) (𝓝 0) := by
      simpa using ((tendsto_id (α := ℂ) (x := 𝓝 0)).mul_const (r z)).norm
    exact hn.eventually (ge_mem_nhds (Real.exp_pos _))
  filter_upwards [this] with c hc
  exact (entry_bill T hl hu hx ha h _ hc).trans_lt he

end OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Entrywise
