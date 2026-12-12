module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.SlotRead
public import OAI.NumberTheory.Transcendence.MumfordTate.L.InstrBound
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse

/-!
# Terminal word kernels

For the flat-model path expansion, a pair of loop itineraries gives a word of
transported letters. Each letter moves sheet sectors by permutation. In each
output sector the corresponding block is polynomial in the top point; record
one "stamp" of carry data per step to specify which polynomial.

We then prepare Taylor kernels for the words, with tags independent even of
the starting width. This allows terminal drifts in all top variables.

See paper 1 §§L.8–9.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L.Slot
open Curves Compiler Matrix PolyAction MatrixApprox MvPolynomial
open scoped Matrix.Norms.Operator Kronecker

variable {T F Sh : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  {G : Core T F} {n : ℕ} [NeZero n] [Fintype Sh] [DecidableEq Sh]

abbrev Param := MvPolynomial ℕ ℂ
abbrev Form (T : Type) := MvPolynomial T Param

namespace Form

section
omit [Fintype T] [DecidableEq T]

abbrev atPt (a : ℕ → ℂ) (x : T → ℂ) : Form T →+* ℂ :=
  eval₂Hom (MvPolynomial.eval a) x

def lit (z : ℂ) : Form T := C (C z)
def knob (i : ℕ) : Form T := C (X i)

variable (a : ℕ → ℂ) (x : T → ℂ)

lemma atPt_lit (z) : atPt a x (lit z) = z := by simp [lit, atPt]
lemma atPt_knob (i) : atPt a x (knob i) = a i := by simp [knob, atPt]
lemma deg_lit (z) : (lit (T := T) z).totalDegree ≤ 0 := (totalDegree_C _).le
lemma deg_knob (i) : (knob (T := T) i).totalDegree ≤ 0 := (totalDegree_C _).le

end

omit [DecidableEq T] in
def linear (r : T → ℂ) (c : ℂ) : Form T := (∑ j, lit (r j) * X j) + lit c

omit [DecidableEq T] in
lemma atPt_linear (a) (x r : T → ℂ) (c) :
    atPt a x (linear r c) = r ⬝ᵥ x + c := by
  simp [linear, lit, dotProduct]

omit [DecidableEq T] in
lemma deg_linear (r : T → ℂ) (c) :
    (linear r c).totalDegree ≤ 1 := by
  refine (totalDegree_add ..).trans (max_le
    ((totalDegree_finsetSum ..).trans (Finset.sup_le fun j _ => ?_))
    ((deg_lit c).trans (by decide)))
  apply (totalDegree_mul ..).trans
  simp [lit]

def speak (p : G.Loop) (c : ℂ) : Instr F (Form T) where
  r i := lit (G.readC p (.inl i))
  b := linear (G.readC p ∘ Sum.inr) c
  w i := lit (G.writeCol p i)

lemma atPt_speak (a x) (p : G.Loop) (c) :
    (speak p c).map (atPt a x) = Cast.voice (G.readC p) (G.writeCol p) x c :=
  Instr.ext (funext fun _ => atPt_lit ..) (atPt_linear ..)
    (funext fun _ => atPt_lit ..)

def step (p : G.Loop) (c : F → ℂ) (d : ℕ) : Matrix (Mon F d) (Mon F d) (Form T) :=
  pull d ((G.MC p).val.toBlocks₁₁.map lit)
    (fun i => linear ((G.MC p).val.toBlocks₁₂ i) (c i))

lemma atPt_step (a x) (p : G.Loop) (c) (d) :
    (step p c d).map (atPt a x) =
      pull d (G.MC p).val.toBlocks₁₁ ((G.MC p).val.toBlocks₁₂ *ᵥ x + c) := by
  rw [step, map_pull]
  exact congrArg₂ _ (Matrix.ext fun _ _ => atPt_lit ..) (funext fun _ => atPt_linear ..)

lemma deg_step (p : G.Loop) (c) (d) :
    (Fee.mvDegree Param T).Mat (d*1) (step p c d) :=
  fun i j => totalDegree_affMat_le
    (fun _ _ => (deg_lit _).trans (by decide)) (fun _ => deg_linear ..) j i

lemma deg_speak (p : G.Loop) (c) (op : Op T F) (i d e) :
    (Fee.mvDegree Param T).Mat (4*d*1) ((speak p c).mat op (knob i) d e) :=
  Instr.fee_mat (f := Fee.mvDegree Param T) (D := 1) (I := speak p c) (a := knob i) op
     (fun _ => (deg_lit _).trans (by decide)) (deg_linear ..)
    (fun _ => (deg_lit _).trans (by decide)) ((deg_knob i).trans (by decide)) d e

end Form

/-- Decompose a terminal letter into reading (at the output loop) and change. -/
lemma split_letter {B : Base} {S M : ℕ → Type}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
    (P : Payload B S M) (i) (h : (P.stage i).Valid) (p r : B.Loop) :
    P.letter i p r =
      P.letter i p p * (((P.stage i).mon (p.symm.trans r))⁻¹.val ⊗ₖ 1) := by
  rw [h.mon_trans, h.mon_symm, _root_.mul_inv_rev, inv_inv, Units.val_mul]
  unfold Payload.letter warped
  rw [Matrix.mul_assoc _ _ ((_ * _) ⊗ₖ _), ← mul_kronecker_mul,
    Matrix.mul_one, ← mul_assoc, Units.inv_mul, one_mul]

namespace Plan
open Form
variable (P : Plan G)

def rlen := ⌈P.J⌉₊ + ⌈P.J⌉₊
abbrev Stamp := Option F → Swatch P.A P.rlen P.q

abbrev Pair (i : ℕ) := PM T F (width P.k i)

variable (t : P.alpha.Tag)

def listen (i : ℕ) : G.Loop := P.alpha.out t i
def turn (i : ℕ) : G.Loop := (P.listen t i).symm.trans (P.alpha.inp t i)

def rune (i : ℕ) (z : P.Stamp) : Matrix (P.Pair (i+1)) (P.Pair i) (Form T) :=
  (speak (P.listen t i) (z none).val).mat (P.sc.op i) (knob i)
      (width P.k i) (width P.k (i+1)) *
    (step (P.turn t i) (fun j => (z (some j)).val) (width P.k i) ⊗ₖ 1)

lemma deg_rune (i) (z) :
    (Fee.mvDegree Param T).Mat (5 * width P.k i) (P.rune t i z) := by
  refine Fee.Mat.up (Fee.Mat.mul (deg_speak _ _ _ _ _ _)
    (Fee.Mat.kron (deg_step _ _ _) (Fee.Mat.one (a := 0)))) ?_
  omega

/-- Word form with specified stamps; index stamps from outside in. -/
def glyph : (i : ℕ) → (Fin i → P.Stamp) → Matrix (P.Pair i) (P.Pair 0) (Form T)
  | 0, _ => 1
  | i+1, z => P.rune t i (z 0) * glyph i (fun j => z j.succ)

lemma deg_glyph (i) (z) :
    (Fee.mvDegree Param T).Mat (5 * width P.k i) (P.glyph t i z) := by
  induction i with
  | zero => rw [glyph]; exact .one
  | succ i ih =>
    rw [glyph]
    refine ((P.deg_rune t i (z 0)).mul (ih (fun j => z j.succ))).up ?_
    rw [width_succ]
    omega

private lemma map_right {I J K R S : Type} [CommRing R] [CommRing S] [DecidableEq K]
    (f : R →+* S) (A : Matrix I J R) :
    (A ⊗ₖ (1 : Matrix K K R)).map f = (A.map f) ⊗ₖ 1 := by
  ext
  simp [kroneckerMap_apply, one_apply, apply_ite f]

open Curves.Kernel (Short)
variable {X : Shot G n Sh P.q} (h : X.Sound P.A) (a : ℕ → ℂ)
include h

lemma at_rune (i) (s : Sh) :
    ∃ z, (P.rune t i z).map (atPt a (X.W s)) =
      (X.speaker (P.listen t i) s).mat (P.sc.op i) (a i) (width P.k i) (width P.k (i+1)) *
        ((pullback _ (X.cast.change (P.turn t i) s)).val ⊗ₖ 1) := by
  obtain ⟨h₁,h₂⟩ := P.work.quick t i
  have hl : Short P.J P.rlen (P.listen t i) :=
    Short.mono_length h₁ (Nat.le_add_right ..)
  have ht : Short P.J P.rlen (P.turn t i) :=
    Short.trans (Short.symm h₁) h₂
  refine ⟨fun j => j.elim ⟨_, h.read hl s⟩ (fun k => ⟨_, h.slide ht s k⟩), ?_⟩
  rw [rune, Matrix.map_mul, Instr.map_mat, atPt_speak, atPt_knob, map_right, atPt_step]
  congr 2
  change pull _ _ (_ + fun j => (X.slide _ _ j : ℂ)) = _
  rw [← X.offset]
  rfl

lemma lane_letter (i) :
    ∃ z : Sh → P.Stamp,
      (X.cast.load P.q P.sc a P.k).letter i (P.alpha.out t i) (P.alpha.inp t i) =
        layout (lane (X.X.move (P.turn t i))
          (fun s => (P.rune t i (z s)).map (atPt a (X.W s)))) := by
  choose z hz using P.at_rune t h a i
  refine ⟨z, ?_⟩
  simp only [hz]
  rw [split_letter, X.letter]
  · simp only [Cast.load, Cast.inv_mon]
    rw [lane_kron, ← layout_mul, lane_mul]
    rfl
  · exact X.cast.stage_valid _ h.valid

lemma lane_word (i) :
    ∃ p : G.Loop, ∃ z : Sh → Fin i → P.Stamp,
      (X.cast.load P.q P.sc a P.k).word i (P.alpha.out t) (P.alpha.inp t) =
        layout (lane (X.X.move p)
          (fun s => (P.glyph t i (z s)).map (atPt a (X.W s)))) := by
  induction i with
  | zero =>
    refine ⟨.refl _, fun _ => Fin.elim0, ?_⟩
    simp only [h.valid.move_refl, glyph, Matrix.map_one, _root_.map_zero, _root_.map_one,
      Equiv.Perm.coe_one, Payload.word, msteps]
    rw [lane_one, layout_one]

  | succ i ih =>
    obtain ⟨p,z,hz⟩ := ih
    obtain ⟨w,hw⟩ := P.lane_letter t h a i
    refine ⟨(P.turn t i).trans p,
      fun s => Fin.cons (w s) (z (X.X.move (P.turn t i) s)), ?_⟩
    rw [Payload.word, msteps, ← Payload.word, hw, hz, ← layout_mul, lane_mul, h.valid.move_trans]
    simp only [glyph, Fin.cons_zero, Fin.cons_succ, Matrix.map_mul, h.move]
    rfl

end Plan

/-! ## Taylor truncation

For fixed word forms we only need qualitative (asymptotic) control on the
error. Polynomial dependence on command parameters ensures uniformity.
-/

namespace Form
section
omit [DecidableEq T]

open Filter

def derivative (p : Form T) (a : ℕ → ℂ) (e : T →₀ ℕ) : MvPolynomial T ℂ :=
  MvPolynomial.map (MvPolynomial.eval a) (hasse e p)

omit [Fintype T] in
lemma deg_derivative (p : Form T) (a) (e) :
    (derivative p a e).totalDegree ≤ p.totalDegree := by
  apply le_trans _ ((totalDegree_hasse_le e p).trans (Nat.sub_le ..))
  exact Finset.sup_mono (support_map_subset ..)

/-- Truncate the Taylor expansion at total order d (inclusive). -/
def approx (d : ℕ) (p : Form T) (a : ℕ → ℂ) (x y : T → ℂ) : ℂ :=
  ∑ e : Mon T d, monoEval e.val (x - y) * MvPolynomial.eval y (derivative p a e.val)

lemma approx_err (d : ℕ) (p : Form T) (a : ℕ → ℂ) {x y : T → ℂ}
    {δ : ℝ} (h : ‖x - y‖ ≤ δ) (hδ : δ ≤ 1) :
    ‖atPt a x p - approx d p a x y‖ ≤
      (∑ e ∈ (hasseSeries p).support, ‖atPt a y (hasse e p)‖) * δ^d := by
  classical
  let f e := atPt a y (hasse e p) * monoEval e (x-y)
  let s := (hasseSeries p).support
  have hall : atPt a x p = ∑ e ∈ s, f e := by
    have g := eval₂Hom_add_vars p (MvPolynomial.eval a) y (x-y)
    rwa [add_sub_cancel] at g

  have hs : (∑ e ∈ s with e.degree ≤ d, f e) = approx d p a x y := by
    trans ∑ e ∈ (Finset.univ : Finset (Mon T d)).image Mon.val, f e
    · apply Finset.sum_subset
      · exact fun e he => Finset.mem_image.mpr
          ⟨⟨e,(Finset.mem_filter.mp he).2⟩,Finset.mem_univ _,rfl⟩
      · intro e he hn
        obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp he
        have hem : m.val ∉ (hasseSeries p).support :=
          fun h => hn (Finset.mem_filter.mpr ⟨h,m.le⟩)
        rw [mem_support_hasseSeries, not_not] at hem
        unfold f; rw [hem, _root_.map_zero, zero_mul]
    · rw [Finset.sum_image Mon.val_injective.injOn]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [derivative, eval_map, mul_comm]
      rfl

  have hd : 0 ≤ δ := (norm_nonneg _).trans h
  rw [hall, ← Finset.sum_filter_add_sum_filter_not s (fun e => e.degree ≤ d), hs,
    add_sub_cancel_left, Finset.sum_mul]
  refine (norm_sum_le ..).trans (le_trans ?_
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun e => ¬e.degree ≤ d) s)
      (by intros; positivity)))
  refine Finset.sum_le_sum fun e he => (norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_left ((norm_monoEval_le hd ((pi_norm_le_iff_of_nonneg hd).mp h) e).trans
      (pow_le_pow_of_le_one hd hδ (le_of_not_ge (Finset.mem_filter.mp he).2))) (norm_nonneg _))

private structure Window (T : Type) where
  b : ℝ
  a : ℕ → ℂ
  y : T → ℂ
  ha : ∀ i, ‖a i‖ ≤ b
  hy : ∀ i, ‖y i‖ ≤ b

omit [Fintype T] in
private lemma slow_atPt (p : Form T) :
    Slow Window.b (fun w => atPt w.a w.y p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [atPt, eval₂Hom_C]
    induction c using MvPolynomial.induction_on with
    | C => simp only [eval_C]; exact Slow.const _
    | add p q hp hq => simp only [_root_.map_add]; exact hp.add hq
    | mul_X p i hp =>
      simp only [_root_.map_mul, eval_X]; exact hp.mul (.of_le fun w => w.ha i)
  | add p q hp hq => simp only [_root_.map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [atPt, _root_.map_mul, eval₂Hom_X']; exact hp.mul (.of_le fun w => w.hy i)

def Controlled (p : Form T) (N : ℝ) (m : ℕ) : Prop :=
  ∀ d (a : ℕ → ℂ), (∀ i, ‖a i‖ ≤ cap N m) →
    ∀ {x y : T → ℂ}, ‖y‖ ≤ cap N m ^ 2 → ∀ {δ : ℝ}, ‖x-y‖ ≤ δ → δ ≤ 1 →
      ‖atPt a x p - approx d p a x y‖ ≤ Real.exp m * δ^d

lemma controlled_evt (p : Form T) :
    ∀ᶠ N in atTop, ∀ᶠ m in atTop, Controlled p N m := by
  have h : Slow Window.b (fun w => ∑ e ∈ (hasseSeries p).support,
      ‖atPt w.a w.y (hasse e p)‖) := Slow.sum fun e _ => by
    simpa [Slow] using slow_atPt (hasse e p)
  obtain ⟨c,hc⟩ := h.bound.exists
  filter_upwards [cap_absorb one_pos (2*c), eventually_gt_atTop 0] with N hc' hN
  filter_upwards [cap_large hN 2] with m hm
  intro d a ha x y hy δ hd h1
  have hb := le_self_pow₀ (one_le_two.trans hm) (by decide : 2 ≠ 0)
  refine (approx_err d p a hd h1).trans (mul_le_mul_of_nonneg_right ?_
    (pow_nonneg ((norm_nonneg _).trans hd) _))
  let w : Window T := ⟨_,a,y,fun i => (ha i).trans hb,fun i => (norm_le_pi_norm y i).trans hy⟩
  refine (le_abs_self _).trans ((hc w (hm.trans hb)).trans ?_)
  simpa [w, cap, pow_mul] using hc' m

end
end Form

namespace Plan

open Form Filter Fintype
variable (P : Plan G)

abbrev Stamps := Fin P.sc.len → P.Stamp
abbrev Orders := Mon T ⌈P.J⌉₊

def kernel (a : ℕ → ℂ) : BlockKernel T F P.k P.sc.len where
  Tag := P.alpha.Tag × P.Stamps × P.Orders
  ker i := (P.glyph i.1 P.sc.len i.2.1).map (fun p => derivative p a i.2.2.val)

lemma kernel_degree (a : ℕ → ℂ) : (P.kernel a).LowDeg (factor P.A * P.k) := by
  rintro ⟨t,z,e⟩ i j
  refine (deg_derivative (P.glyph t _ z i j) a e.val).trans
    (le_trans (P.deg_glyph t _ z i j) ?_)
  rw [width_eq, ← mul_assoc, factor]
  apply Nat.mul_le_mul_right
  refine (Nat.mul_le_mul_right _ (by decide : 5 ≤ 2^3)).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h := P.two
  have h1 := P.len
  have h2 := Nat.pow_lt_pow_right h (by decide : 5 < 6)
  have h3 := Nat.pow_lt_pow_right h (by decide : 6 < 7)
  have h4 := Nat.pow_lt_pow_right h (by decide : 7 < 200)
  omega

def bits := P.A * (P.rlen + 6) * 2 * card (Option F) * P.sc.len + ⌈P.J⌉₊ * card T

lemma bits_encode : card (P.Stamps × P.Orders) ≤ 2 ^ P.bits := by
  rw [card_prod, card_fun, card_fin, card_fun, bits, pow_add (2:ℕ), pow_mul,
    pow_mul _ _ (card (Option F)), pow_mul _ _ (card T)]
  refine Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left (swatch_card P.hc.ge ..) _) _)
    ((Mon.card_le ..).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self _))

lemma bits_fit : P.J + P.bits ≤ P.D := by
  have hj : 100 ≤ P.J := P.B100.trans P.BJ
  have hb := P.Bpos
  have hb1 := P.B1
  have hB := P.B100
  have hr : (P.rlen : ℝ) + 6 ≤ P.B^201 := by
    rw [rlen, Nat.cast_add, pow_succ _ 200]
    apply le_trans _ (mul_le_mul P.Jle (by linarith : 4 ≤ P.B) (by norm_num) (by positivity))
    linarith [Nat.ceil_lt_add_one P.Jpos.le]
  have hceil : (⌈P.J⌉₊ : ℝ) ≤ P.B^201 := le_trans (by unfold rlen; push_cast; linarith) hr
  have hd := P.hc.dim
  have ht : (card T : ℝ) ≤ P.B := le_trans (Nat.cast_le.mpr (by omega)) P.AB
  have hf : (card (Option F) : ℝ) ≤ P.B^2 := by
    rw [card_option, Nat.cast_add, Nat.cast_one]
    have : (card F : ℝ) ≤ P.B := le_trans (Nat.cast_le.mpr (by omega)) P.AB
    nlinarith

  have hl : (P.sc.len : ℝ) ≤ P.B^5 := by
    apply (Nat.cast_le.mpr P.len).trans
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) P.AB _
  have h1 : P.J ≤ P.B^210 := P.Jle.trans (pow_le_pow_right₀ hb1 (by decide))
  have h2 : P.B * P.B^201 * P.B * P.B^2 * P.B^5 = P.B^210 := by ring
  have h3 : P.B^201 * P.B ≤ P.B^210 := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hb1 (by decide)

  unfold bits
  push_cast
  calc
    _ ≤ P.B^210 + (P.B^210 + P.B^210) :=
      add_le_add h1 (add_le_add (by
        rw [← h2]
        have := P.AB
        have := P.B2
        gcongr) ((mul_le_mul hceil ht (by positivity) (by positivity)).trans h3))
    _ = 3 * P.B^210 := by ring
    _ ≤ P.B * P.B^210 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ P.D := by
      rw [← pow_succ', P.Deq]; exact pow_le_pow_right₀ hb1 (by decide)

lemma cheap : Cheap P.A P.H P.K P.ρ P.kernel := by
  refine fun a => ⟨?_, P.kernel_degree a⟩
  have h : (card (P.Stamps × P.Orders) : ℝ) ≤ Real.exp P.bits := by
    apply (Nat.cast_le.mpr P.bits_encode).trans
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_one (P.bits:ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
  change ((card (P.alpha.Tag × P.Stamps × P.Orders)) : ℝ) ≤ Real.exp P.D
  rw [card_prod, Nat.cast_mul]
  apply le_trans _ (Real.exp_le_exp_of_le P.bits_fit)
  rw [Real.exp_add]
  exact mul_le_mul P.work.count h (by positivity) (by positivity)

def gate (m : ℕ) (f : P.alpha.Tag → Matrix (Fin m) (Fin m) ℂ)
    (g : P.alpha.Tag → Sh → Sh) (z : P.alpha.Tag → Sh → P.Stamps)
    (φ : Sh → Form T → ℂ) : ScriptMat T F Sh P.k m P.sc.len ℂ :=
  layout (∑ t, f t ⊗ₖ layout (lane (g t)
    (fun s => (P.glyph t _ (z t s)).map (φ s))))

lemma gate_exact (X : Shot G n Sh P.q) (h : X.Sound P.A)
    (a : ℕ → ℂ) (m) (f : P.alpha.Tag → Matrix (Fin m) (Fin m) ℂ) :
    ∃ p : P.alpha.Tag → G.Loop, ∃ z,
      (X.cast.load P.q P.sc a P.k).expansion m P.sc.len P.alpha f =
        P.gate m f (fun t => X.X.move (p t)) z (fun s => atPt a (X.W s)) := by
  choose p z hp using fun t => P.lane_word t h a P.sc.len
  refine ⟨p,z,?_⟩
  simp only [Payload.expansion, hp]
  rfl

variable {m : ℕ} (f : P.alpha.Tag → Matrix (Fin m) (Fin m) ℂ)
  (g : P.alpha.Tag → Sh → Sh) (z : P.alpha.Tag → Sh → P.Stamps)

omit [Fintype Sh] in
lemma gate_apply (φ : Sh → Form T → ℂ) (i j : Fin m × Sh) (v u) :
    display (P.gate m f g z φ) (i,v) (j,u) =
      ∑ t, f t i.1 j.1 *
        if j.2 = g t i.2 then φ i.2 (P.glyph t _ (z t i.2) v u) else 0 := by
  rw [display, gate, submatrix_apply, layout_apply, Matrix.sum_apply]
  rfl

omit [Fintype Sh] in
lemma gate_approx (a : ℕ → ℂ) (W W' : Sh → T → ℂ)
    (fix : ∀ t s, W' (g t s) = W' s) :
    Expands (fun i : Fin m × Sh => W' i.2) (P.kernel a)
      (display (P.gate m f g z fun s p => approx ⌈P.J⌉₊ p a (W s) (W' s))) := by
  classical
  let aux (k : P.alpha.Tag × P.Stamps × P.Orders) (i j : Fin m × Sh) :=
    if j.2 = g k.1 i.2 ∧ k.2.1 = z k.1 i.2 then
      f k.1 i.1 j.1 * monoEval k.2.2.val (W i.2 - W' i.2) else 0
  dsimp only [Expands, kernel]
  refine ⟨fun k => of (aux k), ?_, ?_⟩
  · intro k i j h
    dsimp only [of_apply, aux] at h ⊢
    split at h
    · next he => rw [he.1, fix]
    · contradiction
  · intro i j v u
    rw [P.gate_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun t _ => ?_)

    rw [Fintype.sum_prod_type_right]
    by_cases h : j.2 = g t i.2
    · simp [h, aux, ite_mul, approx, Finset.mul_sum, mul_assoc]
    · simp [h, aux]

/-- Sheet-free part of the capacity. -/
def mass : ℝ := ((factor P.A : ℝ) * P.k) ^ (card T + 2 * card F)

structure Noon (N : ℝ) (m : ℕ) : Prop extends P.Day N m where
  plenty : 1 + P.A + ‖G.P⁻¹.val‖ ≤ cap N m
  paid : P.mass ≤ Real.exp m
  controls : ∀ t z i j, Controlled (P.glyph t P.sc.len z i j) N m

lemma noons : ∀ᶠ N in atTop, ∀ᶠ m in atTop, P.Noon N m := by
  have hall : ∀ᶠ N in atTop, ∀ᶠ m in atTop,
      ∀ t z i j, Controlled (P.glyph t P.sc.len z i j) N m := by
    simp only [eventually_all]
    intros
    apply controlled_evt
  filter_upwards [P.days, eventually_gt_atTop 0, hall] with N hd hN ha
  have h : ∀ᶠ m : ℕ in atTop, P.mass ≤ Real.exp m := by
    simpa [cap] using cap_large one_pos P.mass
  filter_upwards [hd, cap_large hN (1 + P.A + ‖G.P⁻¹.val‖), h, ha]
    with m hd hp h ha using ⟨hd,hp,h,ha⟩

def drift (m : ℕ) := Real.exp (-(m:ℝ) / P.A)

lemma drift_le : P.drift m ≤ 1 :=
  Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by simp) (Nat.cast_nonneg _))

namespace Noon
variable {P : Plan G} {N : ℝ} (h : P.Noon N m)
include h

lemma late' : P.J ≤ m := P.work.le.trans h.late
lemma one : (1 : ℝ) ≤ m := P.B1.trans (P.BJ.trans h.late')

lemma room_point (X : Shot G n Sh P.q) (hx : X.Sound P.A) (hz : ‖X.z‖ ≤ cap N m)
    (s : Sh) (y) (hy : ‖X.W s - y‖ ≤ P.drift m) : ‖y‖ ≤ cap N m ^ 2 := by
  have hd : ‖(fun j => (X.d s j : ℂ))‖ ≤ (P.A:ℝ) := by
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun j => ?_
    rw [Complex.norm_ratCast, ← Real.norm_eq_abs, Rat.norm_cast_real]
    exact (hx.lifts.2 s j).bound
  have hw : ‖X.W s‖ ≤ P.A + ‖G.P⁻¹.val‖ * cap N m :=
    (norm_add_le ..).trans (add_le_add hd ((linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _))))
  rw [← sub_sub_self (X.W s) y]
  apply (norm_sub_le ..).trans
  apply (add_le_add hw (hy.trans P.drift_le)).trans
  nlinarith [h.room, h.plenty, P.apos]

lemma gain :
    (card P.alpha.Tag : ℝ) * (Real.exp (P.H*m) *
      (Real.exp m * P.drift m ^ ⌈P.J⌉₊)) ≤ Real.exp (-(2*P.K*m)) := by
  have hcost : 5*P.K*(P.A:ℝ) ≤ ⌈P.J⌉₊ := by
    apply le_trans _ (Nat.le_ceil P.J)
    calc
      _ ≤ P.B * P.B * P.B := by
        have := P.Kpos; have := P.Bpos
        gcongr
        · linarith [P.B100]
        · exact P.KB
        · exact P.AB
      _ = P.B^3 := by ring
      _ ≤ P.J := by
        rw [P.Jeq]
        exact (pow_le_pow_right₀ P.B1 (by decide : 3 ≤ 100)).trans
          (pow_le_pow_left₀ P.Bpos.le (by linarith [P.Bpos]) _)
  rw [drift, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  have hcount : (card P.alpha.Tag : ℝ) ≤ Real.exp P.J := P.work.count
  apply (mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp, mul_div_left_comm]
  have hd := (le_div_iff₀ P.apos).mpr hcost
  nlinarith [P.HK, P.K1, h.late']

omit h [Fintype Sh] [DecidableEq Sh] [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F] in
private lemma display_err {k s} {M V : ScriptMat T F Sh k m s ℂ} {b : ℝ}
    (bd : ∀ i j v u, ‖display M (i,v) (j,u) - display V (i,v) (j,u)‖ ≤ Real.exp b) :
    MatSmall b (M - V) := by
  rintro ⟨⟨i,r,v⟩,w⟩ ⟨⟨j,t,x⟩,y⟩
  exact bd (i,r) (j,t) (v,w) (x,y)

lemma gate_near (X : Shot G n Sh P.q) (hx : X.Sound P.A) (hz : ‖X.z‖ ≤ cap N m)
    {a : ℕ → ℂ} (ha : ∀ i, ‖a i‖ ≤ cap N m)
    {W' : Sh → T → ℂ}
    (close : ∀ s, ‖X.W s - W' s‖ ≤ P.drift m)
    (fixed : ∀ p i, W' (X.X.move p i) = W' i)
    (f : P.alpha.Tag → Matrix (Fin m) (Fin m) ℂ) (hf : ∀ t, MatSmall (P.H*m) (f t)) :
    ∃ D, Expands (fun i => W' i.2) (P.kernel a) (display D) ∧
      Near 0 (-(2*P.K*m))
        ((X.cast.load P.q P.sc a P.k).expansion m P.sc.len P.alpha f) D := by
  obtain ⟨p,z,he⟩ := P.gate_exact X hx a m f
  rw [he]
  refine ⟨_, P.gate_approx f (fun t => X.X.move (p t)) z a X.W W'
    (fun _ _ => fixed _ _), ?_⟩

  apply MatSmall.near
  refine display_err fun i j v u => ?_
  rw [gate_apply, gate_apply, ← Finset.sum_sub_distrib]
  apply le_trans _ h.gain
  rw [← Finset.card_univ, ← nsmul_eq_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ fun t _ => ?_)
  rw [← mul_sub]
  refine (norm_mul_le ..).trans (mul_le_mul (hf _ _ _) ?_ (norm_nonneg _) (Real.exp_pos _).le)
  split
  · exact h.controls _ _ _ _ _ a ha (h.room_point X hx hz _ _ (close _)) (close _) P.drift_le
  · rw [sub_self, norm_zero]
    unfold drift
    positivity

omit [DecidableEq Sh] in
lemma logFoot (hs : (card Sh : ℝ) ≤ Real.exp ((P.A:ℝ)*m)) (i : ℕ) (hi : i ≤ P.sc.len) :
    Real.log (card ((Fin m × St F Sh P.k i) × Mem T F P.k i)) ≤ 2*P.H*m := by
  have c := P.capacity Sh i hi
  rw [card_prod, card_prod, card_fin, mul_assoc, ← card_prod, Nat.cast_mul]
  rcases (show ∀ r : ℝ, 0 ≤ r → r = 0 ∨ 0 < r from fun _ e => e.eq_or_lt.imp Eq.symm id)
    ((m:ℝ) * card (St F Sh P.k i × Mem T F P.k i)) (by positivity) with hz | hp
  · rw [hz, Real.log_zero]
    have := P.Hpos
    positivity
  rw [Real.log_le_iff_le_exp hp]
  calc
    _ ≤ (m:ℝ) * (card Sh * P.mass) :=
      mul_le_mul_of_nonneg_left c (Nat.cast_nonneg m)
    _ ≤ Real.exp m * (Real.exp ((P.A:ℝ)*m) * Real.exp m) := by
      have : 0 ≤ P.mass := by unfold mass; positivity
      gcongr
      · linarith [Real.add_one_le_exp m]
      · exact h.paid
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [P.AH, P.H100]

omit [DecidableEq Sh] in
lemma finish (hs : (card Sh : ℝ) ≤ Real.exp ((P.A:ℝ)*m))
    {W' : Sh → T → ℂ} {a : ℕ → ℂ} {r : ℝ}
    {U V A D : ScriptMat T F Sh P.k m P.sc.len ℂ}
    (state : StateFrom (P.H*m) U V)
    (major : Near r (-(2*P.K*m)) V A)
    (minor : Near 0 (-(2*P.K*m)) A D)
    (expands : Expands (fun i => W' i.2) (P.kernel a) (display D)) :
    Ends r P.K (P.kernel a) W' U := by
  obtain ⟨L,R,hL,hR,rfl⟩ := state
  have both := major.trans minor
  rw [add_zero, max_self] at both
  refine ⟨D,L,R,expands,
    ((both.mul_left (hL.kronecker .one)).mul_right (hR.kronecker .one)).mono le_rfl ?_⟩
  nlinarith [h.logFoot hs 0 (Nat.zero_le _), h.logFoot hs _ le_rfl, P.K100, P.H100, h.one]

theorem works (hs : (card Sh : ℝ) ≤ Real.exp ((P.A:ℝ)*m))
    (phys : Bool) (X : Charts G n Sh) (hx : X.Valid)
    (ok : Okay phys P.d P.cut (cap N m) X) :
    Works phys P.A P.R P.K P.ρ P.q P.k P.sc P.t P.a N m P.kernel X where
  good {d} hd {z} hz :=
    h.toDay.ready ⟨X,d,z⟩ ⟨P.hc,hx,hd⟩ ok hz
  terminal σ {a} ha {d} hd {z} hz {W'} close fixed := by
    let Y : Shot G n Sh P.q := ⟨X,d,z⟩
    have g := h.toDay.run (X := Y) hx ok hz (fun i _ => ha i)
    obtain ⟨f,hf,_,major⟩ := g.terminal σ
    obtain ⟨D,de,minor⟩ := h.gate_near Y ⟨P.hc,hx,hd⟩ hz ha close fixed f hf
    refine h.finish hs ?_ major minor de
    cases phys
    · exact (g.ordinary rfl _).2
    · exact (g.physical _).2

end Noon

lemma ordinary [Nonempty T] (X : Family G n)
    (hx : ∀ u, (X u).Valid) (hn : Numbered X) :
    ∀ᶠ (N : ℝ) in atTop, ∀ᶠ (m : ℕ) in atTop,
      (∀ u, Works false P.A P.R P.K P.ρ P.q P.k P.sc P.t P.a N m P.kernel (X u)) ∧
        Ordinary P.A P.H P.K P.ρ P.q P.k P.sc P.t N m X := by
  filter_upwards [P.noons, eventually_gt_atTop 0] with N hn0 hN
  have size : ∀ᶠ m : ℕ in atTop, (card (F → ZMod n) : ℝ) ≤ Real.exp ((P.A:ℝ)*m) :=
    (Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop P.apos)).eventually (eventually_ge_atTop _)
  filter_upwards [hn0, size, eventually_all.mpr (fun u =>
    okay_evt (X u) (hx u) P.d P.cut hN)] with m hm hs ho
  exact ⟨fun u => hm.works hs false _ (hx u) (ho u),
    hm.toDay.ordinary X hx hn ho⟩

end Plan

/-! ## Assembly -/

open Filter

lemma script_runs [Nonempty T] {A : ℕ} (hc : G.Complexity A)
    {sc : Script T F} (prog : Programmable sc.op sc.len) (len : sc.len ≤ A^5)
    {S : G.Scout} (fast : S.Fast A)
    {R H : ℝ} (big : factor A ≤ R) (high : R ≤ H)
    {t : Tape qbar} (h : L.Runs R H sc.len (path S sc) t) :
    Slot.Runs G A R H sc t := by
  refine ⟨h.toSpecial, ?_⟩
  intro q k hk K ρ bigger pos one
  have hh : 1 ≤ H := hc.one_le.trans
    ((Nat.cast_le.mpr (fast_allow hc.ge)).trans (big.trans high))
  have kk := (one_le_pow₀ hh).trans bigger
  obtain ⟨a,unlock⟩ := unlocks S hc sc prog q
  choose cut alpha work using fun d => h.guarantees d (by linarith : 1 ≤ 2*K) pos one
  let P (d) : Plan G :=
    ⟨sc,t,S,A,R,H,K,ρ,q,k,d,cut d,alpha d,a,work d,hc,fast,unlock,len,big,high,bigger,pos,one,hk⟩
  constructor
  · intro d
    filter_upwards [(P d).noons] with N hN
    filter_upwards [hN] with m hm
    refine ⟨(P d).a,(P d).kernel,(P d).cheap, ?_⟩
    intro n _ Sh _ _ hs X hx ok
    exact hm.works hs true X hx ok
  · intro n _ X hx hn
    filter_upwards [(P 0).ordinary X hx hn] with N hN
    filter_upwards [hN] with m hm
    exact ⟨⟨_,_,(P 0).cheap,hm.1⟩,hm.2⟩

lemma recipe_len {A : ℕ} (hc : G.Complexity A) (r : Recipe T F (F ⊕ T) F) :
    r.len ≤ A^5 := by
  apply r.short.trans
  rw [add_comm (Fintype.card T), Fintype.card_sum]
  have hd := hc.dim
  have ha := hc.ge
  calc
    _ ≤ A * A * (3*A) := by gcongr; omega
    _ ≤ A * A * (A*A) := by gcongr; omega
    _ = A^4 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)

end OAI.NumberTheory.Transcendence.MumfordTate.L.Slot

namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Curves.Kernel Compiler Slot

theorem SlotTheorem.assemblyStep [JetTheorem] [CarrierClaim] [HasRecipes] :
    SlotTheorem where
  script {T F} _ _ _ _ _ G := by
    obtain ⟨r⟩ := HasRecipes.make T F (F ⊕ T) F inferInstance
    let sc : Script T F := ⟨r.len,r.cmds⟩
    refine ⟨sc, fun A hc => ?_⟩
    have len : sc.len ≤ A^5 := recipe_len hc r
    refine ⟨len, fun R big => ?_⟩
    obtain ⟨S, fast⟩ := G.scout hc
    have ar := (Nat.cast_le.mpr (fast_allow hc.ge)).trans big
    have short : (sc.len : ℝ) ≤ R := by
      have ha := hc.ge
      apply le_trans _ big
      exact Nat.cast_le.mpr (len.trans
        ((Nat.pow_le_pow_right (by omega) (by decide : 5 ≤ 31)).trans (power_fast ha)))
    obtain ⟨t,h⟩ := JetTheorem.program (hc.toJetGeometry.mono ar)
      sc.len (path S sc) short (fun i _ => quick S hc fast big _)

    have high : R ≤ jetCost R :=
      Function.id_le_iterate_of_id_le (f := Real.exp)
        (fun x => le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp x)) 100 R
    exact ⟨t,script_runs hc r.works len fast big high h⟩

end OAI.NumberTheory.Transcendence.MumfordTate.L
