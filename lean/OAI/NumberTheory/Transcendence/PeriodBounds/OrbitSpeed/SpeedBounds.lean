module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.ShearComposition
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.AuxiliaryShears
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Realify

/-!
# Speed estimates over ranges and rounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

open Matrix

section

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t u : Therm} [StateLaws]
  {a b c d : ComplexState A t Unit} {B : ℝ}

local notation "N" => ComplexState A t Unit

lemma dial_pair (s : ℝ) (a b : N) : (pair a b).dial s = pair (a.dial s) (b.dial s) := by
  simp only [pair, StateSpace.cfamily, StateSpace.creindex, StateSpace.cpile, StateSpace.dial_reindex, StateSpace.dial_pile]
  congr 3; funext i; cases i <;> rfl

lemma rebase_pair (h : t.width = u.width) (a b : N) :
    (pair a b).rebase u = pair (a.rebase u) (b.rebase u) := by
  simp only [pair, StateSpace.cfamily, StateSpace.creindex, StateSpace.cpile, StateSpace.rebase_reindex h, StateSpace.rebase_pile h]
  congr 3; funext i; cases i <;> rfl

omit [Digit] in
lemma on_label {ι : Type} [Fintype ι] [DecidableEq ι] {g : Matrix ι ι ℂ}
    (hg : g.det ≠ 0) :
    (realify g⁻¹.transpose).det ≠ 0 := by
  simp [StateSpace.det_realify, Matrix.det_nonsing_inv, hg]

lemma sliceLow_pair (s : t.Span) (a b : N) :
    (pair a b).sliceLow s = pair (a.sliceLow s) (b.sliceLow s) := by
  simp only [pair, StateSpace.cfamily, StateSpace.creindex, StateSpace.cpile, StateSpace.sliceLow_reindex, StateSpace.sliceLow_pile]
  congr 3; funext i; cases i <;> rfl

lemma sliceHigh_pair (s : t.Span) (a b : N) :
    (pair a b).sliceHigh s = pair (a.sliceHigh s) (b.sliceHigh s) := by
  simp only [pair, StateSpace.cfamily, StateSpace.creindex, StateSpace.cpile, StateSpace.sliceHigh_reindex, StateSpace.sliceHigh_pile]
  congr 3; funext i; cases i <;> rfl

lemma sway_rebase (h : t.width = u.width) (a b : N) {g : Two} (hg : g.det ≠ 0) :
    sway (pair (a.rebase u) (b.rebase u)) g = sway (pair a b) g := by
  rw [← rebase_pair h]
  simp only [sway,StateSpace.wire_eq_label,StateSpace.label, ← StateSpace.rebase_act h (on_label hg)]
  exact (StateSpace.isometry_rebase h).dist_eq ..

lemma sway_slice (a b : N) (s : t.Span) {g : Two} (hg : g.det ≠ 0) :
    sway (pair (a.sliceLow s) (b.sliceLow s)) g ≤ sway (pair a b) g ∧
    sway (pair (a.sliceHigh s) (b.sliceHigh s)) g ≤ sway (pair a b) g := by
  rw [← sliceLow_pair, ← sliceHigh_pair]
  simp only [sway,StateSpace.wire_eq_label,StateSpace.label, ← StateSpace.sliceLow_act s (on_label hg),
    ← StateSpace.sliceHigh_act s (on_label hg)]
  constructor <;> apply le_of_sq_le_sq _ dist_nonneg
  · exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (StateSpace.sq_slice ..)
  · exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) (StateSpace.sq_slice ..)

lemma shear_slice (h : ShearBound a b B) (s : t.Span) :
    ShearBound (a.sliceLow s) (b.sliceLow s) B ∧ ShearBound (a.sliceHigh s) (b.sliceHigh s) B :=
  ⟨⟨h.1, fun z => (sway_slice a b s (vet_upper z)).1.trans (h.2 z)⟩,
   ⟨h.1, fun z => (sway_slice a b s (vet_upper z)).2.trans (h.2 z)⟩⟩

lemma shear_rebase (h : ShearBound a b B) (u : Therm) (hu : u.width = t.width) :
    ShearBound (a.rebase u) (b.rebase u) B :=
  ⟨h.1, fun z => (sway_rebase hu.symm a b (vet_upper z)).trans_le (h.2 z)⟩

lemma more (sp : UnitaryActionLaws) : MoreSpeedAt (A := A) (t := t) where
  speed_dial := speed_dial
  dial_dist := DilationSpeedBound.dist
  shear_mono := shear_mono
  shear_dial := shear_dial
  shear_conj := shear_conj
  shear_slice := shear_slice
  shear_shift h s := shear_rebase h (t.offset s) (by simp)
  shear_rebase := shear_rebase
  shear_self ha _ hd := shear_self_two sp ha hd
  family_move := family_move
  family_dial := family_dial
  orbitMono := OrbitBound_mono
  direct := fun hx _ _ hg => orbit_direct hx hg
  pair_of ha hb _ hd := pair_of ha hb hd
  pair_shear := pair_shear
/-! ## Normalization -/

def adjust (m : Bool) := if m then Real.log (Real.sqrt 2) else 0

lemma down_eq (m : Bool) (a b : N) : down m a b = (a.lowOut b).dial (-(adjust m)) := by
  cases m <;> simp [down, adjust, StateSpace.dial_zero, StateSpace.normalizedLow]

lemma up_eq (m : Bool) (a b : N) : up m a b = (a.highOut b).dial (adjust m) := by
  cases m <;> simp [up, adjust, StateSpace.dial_zero, StateSpace.normalizedHigh]

lemma down_node (ha : a.Maxwell) (hb : b.Maxwell) (m : Bool) : (down m a b).Maxwell :=
  Bool.rec (motive := fun i => (down i a b).Maxwell) (ha.lowOut hb) (ha.normalizedLow hb) m

lemma up_node (ha : a.Maxwell) (hb : b.Maxwell) (m : Bool) : (up m a b).Maxwell :=
  Bool.rec (motive := fun i => (up i a b).Maxwell) (ha.highOut hb) (ha.normalizedHigh hb) m

omit [Digit] [StateLaws] in
lemma adjust_le (m : Bool) :
    Real.exp (adjust m) ≤ loss m ∧ Real.exp (-(adjust m)) ≤ loss m := by
  cases m
  · simp [adjust,loss]
  · have s : 1 ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
    simp [adjust,loss,Real.exp_neg,Real.exp_log (by positivity : (0:ℝ)<Real.sqrt 2)]
    exact (inv_le_one_of_one_le₀ s).trans (by norm_num)

omit [Digit] [StateLaws] in
lemma loss_le (m : Bool) : loss m ≤ 2 := by cases m <;> norm_num [loss]

lemma out_rate (h : ShearBound a b B) {s C : ℝ} (le : Real.exp s ≤ C) :
    ShearBound (a.dial s) b (C * B) := by
  have j := shear_dial h s 0
  rw [StateSpace.dial_zero, sub_zero] at j
  exact shear_mono j (mul_le_mul_of_nonneg_right le h.1)

lemma in_rate (h : ShearBound a b B) {s C : ℝ} (le : Real.exp (-s) ≤ C) :
    ShearBound a (b.dial s) (C * B) := by
  have j := shear_dial h 0 s
  rw [StateSpace.dial_zero, zero_sub] at j
  exact shear_mono j (mul_le_mul_of_nonneg_right le h.1)

lemma shear_out (a b c : N) (m : Bool) :
    Rules (loss m) (ShearBound a c) (ShearBound b c)
      (ShearBound (up m a b) c) (ShearBound (down m a b) c) := by
  rw [up_eq, down_eq]
  have h := Router.move_out a b c
  exact {
    left := fun e => out_rate ⟨e.1, fun z =>
      (h z).1.trans ((min_le_left ..).trans (e.2 z))⟩ (adjust_le m).1
    right := fun e => out_rate ⟨e.1, fun z =>
      (h z).1.trans ((min_le_right ..).trans (e.2 z))⟩ (adjust_le m).1
    sum := fun e f => out_rate ⟨add_nonneg e.1 f.1, fun z =>
      (h z).2.trans ((add_le_add (e.2 z) (f.2 z)).trans_eq (add_mul ..).symm)⟩ (adjust_le m).2
  }

lemma shear_in (a b c : N) (m : Bool) :
    Rules (loss m) (ShearBound c a) (ShearBound c b)
      (ShearBound c (down m a b)) (ShearBound c (up m a b)) := by
  rw [up_eq, down_eq]
  have h := Router.move_in a b c
  have le : Real.exp (- -(adjust m)) ≤ loss m := by rw [neg_neg]; exact (adjust_le m).1
  exact {
    left := fun e => in_rate ⟨e.1, fun z =>
      (h z).1.trans ((min_le_left ..).trans (e.2 z))⟩ le
    right := fun e => in_rate ⟨e.1, fun z =>
      (h z).1.trans ((min_le_right ..).trans (e.2 z))⟩ le
    sum := fun e f => in_rate ⟨add_nonneg e.1 f.1, fun z =>
      (h z).2.trans ((add_le_add (e.2 z) (f.2 z)).trans_eq (add_mul ..).symm)⟩ (adjust_le m).2
  }

/-! ## Speed rules over rounds -/

private def Near (a c : N) (B : ℝ) :=
  ShearBound a c B ∧ ShearBound c a B

omit [A.FlagInterpolation] [A.Fold] [StateLaws] in
private lemma Near.mono (h : Near a c B) {D} (le : B ≤ D) : Near a c D :=
  ⟨shear_mono h.1 le, shear_mono h.2 le⟩

-- The auxiliary c needs links both ways to at least one input,
-- and also the two "cross" bounds.
private lemma race (m : Bool)
    (h : Near a c B ∨ Near b c B)
    (k : ShearBound (a.lowOut b) c (2*B) ∧ ShearBound c (a.highOut b) (2*B)) :
    Near (down m a b) c (4*B) ∧ Near (up m a b) c (4*B) := by
  let r := shear_in a b c m
  let s := shear_out a b c m
  have lo : ShearBound c (down m a b) (loss m * B) :=
    h.elim (fun n => r.left n.2) (fun n => r.right n.2)
  have hi : ShearBound (up m a b) c (loss m * B) :=
    h.elim (fun n => s.left n.1) (fun n => s.right n.1)
  have le : loss m * B ≤ 4*B :=
    mul_le_mul_of_nonneg_right ((loss_le m).trans (by norm_num))
      (h.elim (fun n => n.1.1) (fun n => n.1.1))
  refine ⟨⟨?_,shear_mono lo le⟩, shear_mono hi le, ?_⟩
  · rw [down_eq, show 4*B = 2*(2*B) by ring]
    exact out_rate k.1 ((adjust_le m).2.trans (loss_le m))
  · rw [up_eq, show 4*B = 2*(2*B) by ring]
    exact in_rate k.2 ((adjust_le m).2.trans (loss_le m))

private lemma race_both (m : Bool) (h : Near a c B) (k : Near b c B) :
    Near (down m a b) c (4*B) ∧ Near (up m a b) c (4*B) :=
  race m (.inl h) (by
    rw [_root_.two_mul]
    simpa only [loss, Bool.false_eq_true, ↓reduceIte, one_mul, down, up] using
      And.intro ((shear_out a b c false).sum h.1 k.1) ((shear_in a b c false).sum h.2 k.2))

private lemma adjoin {p : Pack (A := A) (t := t)} (h : Separate p B)
    (m : Bool) {i j} (hne : i ≠ j) :
    Separate (p.adjoin m i j) (16 * B) := by
  obtain ⟨pos,node,g⟩ := h
  let q := (p.adjoin m i j).node
  have old k l (h : k ≠ l) : Near (p.node k) (p.node l) B :=
    ⟨g _ _ h,g _ _ h.symm⟩
  have both r k : Near (q (.inr r)) (p.node k) (4*B) := by
    suffices Near (down m (p.node i) (p.node j)) (p.node k) (4*B) ∧
        Near (up m (p.node i) (p.node j)) (p.node k) (4*B) from
      Bool.rec (motive := fun r => Near (q (.inr r)) _ _) this.1 this.2 r
    obtain rfl|hk := eq_or_ne i k
    · exact race m (.inr (old _ _ hne.symm))
        (Router.left_cross (node _) (g _ _ hne) (g _ _ hne.symm))
    obtain rfl|hk' := eq_or_ne j k
    · exact race m (.inl (old _ _ hne))
        (Router.right_cross (node _) (g _ _ hne) (g _ _ hne.symm))
    exact race_both m (old _ _ hk) (old _ _ hk')
  refine ⟨by positivity, ?_, ?_⟩
  · rintro (k|(_|_))
    · exact node k
    · exact down_node (node i) (node j) _
    · exact up_node (node i) (node j) _
  · rintro (k|r) (l|s) n
    · exact shear_mono (g k l (fun e => n (by rw [e]))) (by linarith)
    · exact shear_mono (both s k).2 (by linarith)
    · exact shear_mono (both r l).1 (by linarith)
    · rw [show 16*B = 4*(4*B) by ring]
      have rev k : Near (p.node k) (q (.inr s)) (4*B) := (both s k).symm
      have := race_both m (rev i) (rev j)
      cases r
      · exact this.1.1
      · exact this.2.1

private lemma near_round {s : Set N} {n} (hx : a ∈ rounds s (n+1))
    (hB : 0 ≤ B) (h : ∀ b ∈ rounds s n, Near b c B) :
    Near a c (4 * B) := by
  rcases hx with e|⟨m,b,hb,d,hd,rfl|rfl⟩
  · exact (h _ e).mono (by linarith)
  · exact (race_both m (h b hb) (h d hd)).1
  · exact (race_both m (h b hb) (h d hd)).2

lemma node_round {s : Set N} (h : ∀ a ∈ s, a.Maxwell) (n : ℕ) :
    ∀ a ∈ rounds s n, a.Maxwell := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rintro a (e|⟨m,b,hb,d,hd,rfl|rfl⟩)
    · exact ih _ e
    · exact down_node (ih _ hb) (ih _ hd) _
    · exact up_node (ih _ hb) (ih _ hd) _

/-- As `together`, without Maxwell. -/
lemma BundleBound.rounds_bound {s : Set N} (h : BundleBound s B) (n : ℕ) :
    BundleBound (rounds s n) (16^n * B) := by
  have := h.1
  induction n with
  | zero => simpa only [pow_zero, one_mul,rounds]
  | succ n ih =>
    refine ⟨by positivity, fun a ha c hc => ?_⟩
    rw [show 16^(n+1)*B = 4*(4*(16^n*B)) by ring]
    have both x hx y hy : Near x y (16^n * B) :=
      ⟨ih.2 x hx y hy, ih.2 y hy x hx⟩
    exact (near_round ha (mul_nonneg (by norm_num) ih.1) fun x hx =>
      (near_round hc ih.1 (fun y hy => both y hy x hx)).symm).1

lemma together {s : Set N} (h : Together s B) (n : ℕ) :
    Together (rounds s n) (16^n * B) := by
  have g : BundleBound s B := ⟨h.1,h.2.2⟩
  have f := g.rounds_bound n
  exact ⟨f.1,node_round h.2.1 n,f.2⟩

lemma dialBound_dial (h : DilationSpeedBound a B) (r : ℝ) : DilationSpeedBound (a.dial r) B := by
  rw [dial_iff h.1, speed_dial, ← dial_iff h.1]; exact h

lemma dial_step (ha : DilationSpeedBound a B) (hb : DilationSpeedBound b B) (m : Bool) :
    DilationSpeedBound (down m a b) (16*B) ∧ DilationSpeedBound (up m a b) (16*B) := by
  have := ha.1
  have key s :
      dist ((a.lowOut b).dial s) (a.lowOut b) ≤ 16*B*|s| ∧
      dist ((a.highOut b).dial s) (a.highOut b) ≤ 16*B*|s| := by
    have d := StateSpace.sq_out (a.dial s) (b.dial s) a b
    have det : (dialMatrix (Unit × Bool) s).det ≠ 0 := dialMatrix_det_ne _ _
    simp only [StateSpace.dial, StateSpace.lowOut_act det, StateSpace.highOut_act det] at d
    have e : _ ≤ (16*B*|s|)^2 := le_trans d (by
      change dist (a.dial s) _ ^ 2 + dist (b.dial s) _ ^ 2 ≤ _
      apply le_trans (b := (B*|s|)^2 + (B*|s|)^2)
      · gcongr
        · exact ha.2 _
        · exact hb.2 _
      · rw [← _root_.two_mul,mul_assoc,mul_pow (16:ℝ)]
        gcongr; norm_num)
    exact ⟨le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans e) (by positivity),
      le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans e) (by positivity)⟩
  rw [down_eq, up_eq]
  exact ⟨dialBound_dial ⟨by positivity, fun s => (key s).1⟩ _,
    dialBound_dial ⟨by positivity, fun s => (key s).2⟩ _⟩

lemma dial_finite {s : Set N} (h0 : 0 ≤ B) (h : ∀ a ∈ s, a.Maxwell ∧ DilationSpeedBound a B) (n : ℕ) :
    ∀ a ∈ rounds s n, a.Maxwell ∧ DilationSpeedBound a (16^n * B) := by
  induction n with
  | zero => simpa only [rounds,pow_zero,one_mul]
  | succ n ih =>
    intro a ha
    refine ⟨node_round (fun _ ha => (h _ ha).1) _ _ ha, ?_⟩
    rw [pow_succ',mul_assoc]
    rcases ha with e|⟨m,b,hb,d,hd,rfl|rfl⟩
    · exact (ih _ e).2.mono (le_mul_of_one_le_left (by positivity) (by norm_num))
    · exact (dial_step (ih b hb).2 (ih d hd).2 m).1
    · exact (dial_step (ih b hb).2 (ih d hd).2 m).2

lemma zip (sp : UnitaryActionLaws) : SpeedAt (A := A) (t := t) where
  dial_iff := dial_iff
  shear_iff := shear_iff
  bound_speed := bound_speed
  bound_ne_top := DilationSpeedBound.bound_ne_top
  speed_le := DilationSpeedBound.speed_le
  speed_limit := speed_limit
  lower_eq := lower_eq
  move_phase ha hb _ _ := move_phase ha hb
  shear_limit := shear_limit
  lower_limit := lower_limit
  move_out _ _ _ := Router.move_out _ _ _
  move_in _ _ _ := Router.move_in _ _ _
  shear_out _ _ _ := shear_out _ _ _
  shear_in _ _ _ := shear_in _ _ _
  finite := together
  local_dial := local_dial
  localized_shear := localized_shear sp
  dial_finite := dial_finite
  orbitLip_iff := orbit_local
  family_of f _ := family_of f
  family_pair h _ _ := family_pair h
  pair_self ha _ := pair_self sp ha
  pair_dial := pair_dial
  pair_rev := pair_rev

end

theorem MoreSpeed.of_prerequisites : StateLaws → UnitaryActionLaws → MoreSpeed := by
  intro _ sp; exact ⟨more sp⟩

theorem Speed.of_prerequisites : StateLaws → UnitaryActionLaws → Speed := by
  intro _ sp; exact ⟨zip sp⟩

theorem DifferentSlots.of_prerequisites : StateLaws → DifferentSlots := by
  intro _ _ _ _ _ _ p B h n
  induction n with
  | zero =>
    rintro q (hq : q = p)
    simpa [hq]
  | succ n ih =>
    rintro _ ⟨q,hq,m,i,j,ne,rfl⟩
    rw [pow_succ',mul_assoc]
    exact adjoin (ih q hq) m ne

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
