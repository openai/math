module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Protocol
import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Height
import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.MaskCost
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Restricting to the packed interior

From an implementation of the exchange permutation in our ambient
slot, cut down to the positions and slots used by the Swap Lemma,
taking one more rank loss at low. We obtain the `Bridge.Exchange`
and `Exchange.Low` specifications, given suitable hypotheses for

* realizing high jumps via small integral displacements;
* interpreting the low displacements (not necessarily small) as
  jumps at the next scale;
* budget and growth bookkeeping;
* the inputs for the ambient protocol.

We also complete the tile counts and schedule estimates, leading
to the general exchange theorem `admitsSwap_of_jump`.

Paper 6 §i21–22.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Swap

open Bridge NumberField Pace
open Real (exp)
open scoped Matrix Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxSynthPendingDepth 4

open Matrix hiding map
open Fintype (card)
open Arith

/-! ## Allowances -/

/-- Required rarity (inverse fraction) of boundary slots at low. -/
def rarity (L : ℕ) : ℕ := ⌈exp (200 * R L)⌉₊

variable {L : ℕ}

structure Allowance (p : Pace L) (w : ℕ) : Prop where
  cost : w * expense p ≤ gateBudget p
  error : exp (w * expense p - precision p) ≤ gateError p
  fault : w * 2 - faultPrecision p ≤ -(M p : ℝ)
  filtration : addition p w ≤ added p
  thin : (w + 1) * exp (-200 * R L) * 2 ≤ exp (-100 * R L)

/-! ## Thin loss for slots at the boundary -/

theorem factors_rare {ι κ S : Type} [Fintype κ] [Semiring S]
    {P : κ → Prop} {D : Matrix ι κ S} (hr : Rare (rarity L) P)
    (hz : ∀ i j, ¬P j → D i j = 0) :
    Factors (thin L κ) D := by
  classical
  refine ⟨Subtype P, inferInstance, ?_, D.submatrix id Subtype.val,
    (1 : Matrix κ κ S).submatrix Subtype.val id, ?_⟩
  · rw [Rare, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hr
    rw [thin, neg_mul, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)]
    have hb : _ ≤ (rarity L : ℝ) := Nat.le_ceil (exp (200 * R L))
    exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans (by exact_mod_cast hr)
  · ext i j
    rw [mul_apply]
    change ∑ k : Subtype P, D i k * (1 : Matrix κ κ S) k j = D i j
    by_cases hj : P j
    · rw [Finset.sum_eq_single_of_mem (⟨j, hj⟩ : Subtype P) (Finset.mem_univ _)]
      · simp
      · intro k _ hk
        rw [Matrix.one_apply_ne (show k.val ≠ j from fun e => hk (Subtype.ext e)), mul_zero]
    · rw [hz i j hj]
      refine Finset.sum_eq_zero (fun k _ => ?_)
      rw [Matrix.one_apply_ne (show k.val ≠ j from fun e => hj (e ▸ k.property)), mul_zero]

variable {d r : Type} [Fintype d] [DecidableEq d]

namespace Frames

variable [Fintype r]
variable {p : Pace L} {F : Frames L d r} {w : ℕ} {σ : Emb}

abbrev Op (p : Pace L) (d r : Type) :=
  Matrix (Index p d r) (Index p d r) (Poly L)

/-- Discard boundary columns of the regular part. -/
theorem trim {B : Op p d r} (hB : ∀ x y, F.Low p σ w x y (cut B x y))
    (hr : Rare (rarity L) (fun y => ¬F.Nice σ w y)) :
    ∃ B' : Op p d r,
      (∀ x y, Clock.Filtered (addition p w) (F.resid σ x y (cut B' x y))) ∧
      Factors (thin L (Index p d r)) (B - B') := by
  classical
  let B' : Op p d r := Matrix.of fun i j => if F.Nice σ w j.2 then B i j else 0
  refine ⟨B', fun x y => ?_, factors_rare (hr.snd _) ?_⟩
  · by_cases h : F.Nice σ w y
    · rw [show cut B' x y = cut B x y from Matrix.ext (by simp [B', h])]
      exact (hB x y 0 (by simpa)).1
    · rw [show cut B' x y = 0 from Matrix.ext (by simp [B', h]), resid_zero]
      exact .zero
  · intro i j hj
    simp [B', not_not.mp hj]

/-! ## Turning residuals into Bridge models -/

variable {t : Tiles}

def expand (e : t.Slot p ↪ r) : t.GateIdx p d ↪ Index p d r :=
  (Function.Embedding.refl _).prodMap e

variable {G : t.Pos → StageGauge L d} {e : t.Slot p ↪ r}

omit [Fintype r] in
theorem gauged_eq (hg : ∀ x, F.G σ (e x) = G (t.pos x))
    {B : Op p d r} {C : Op p d (t.Slot p)}
    (h : ∀ x y, cut C x y = F.resid σ (e x) (e y) (cut B (e x) (e y))) :
    gauged t p G C = B.submatrix (expand e) (expand e) := by
  refine cut_ext (fun x y => ?_)
  rw [gauged, cut_mul_diag, cut_diag_mul, h, ← hg, ← hg, of_resid]
  rfl

omit [Fintype r] in
theorem ideal_eq (hg : ∀ x, F.G inclusion (e x) = G (t.pos x))
    {B : Op p d r} {X : Matrix r r ℂ}
    (h : ∀ x y, F.High p w x y (cut B x y) (X x y))
    (hn : ∀ x, F.Nice inclusion w (e x)) :
    ideal t p G (X.submatrix e e) = B.submatrix (expand e) (expand e) := by
  refine gauged_eq hg fun x y => ?_
  rw [cut_kronecker]
  exact (h (e x) (e y) 0 (by simpa using hn y)).1.symm

theorem low_decompose (hg : ∀ x, F.G σ (e x) = G (t.pos x))
    {D B : Op p d r}
    (hd : Factors (w * thin L (Index p d r)) (D - B))
    (hB : ∀ x y, F.Low p σ w x y (cut B x y))
    (hr : Rare (rarity L) (fun y => ¬F.Nice σ w y))
    (ha : Allowance p w) (hdense : card r ≤ 2 * card (t.Slot p)) :
    ∃ C N : Op p d (t.Slot p),
      (∀ i j, Clock.Filtered (added p) (cut C i j)) ∧
      Factors (exp (-100 * R L) * card (t.GateIdx p d)) N ∧
      gauged t p G C + N = D.submatrix (expand e) (expand e) := by
  obtain ⟨B', hf, hb⟩ := trim hB hr
  let C : Op p d (t.Slot p) := Matrix.of fun x y =>
    F.resid σ (e x.2) (e y.2) (cut B' (e x.2) (e y.2)) x.1 y.1
  refine ⟨C, (D - B').submatrix (expand e) (expand e),
    fun x y => (hf (e x) (e y)).mono ha.filtration, ?_, ?_⟩
  · have hc : (card (Index p d r) : ℝ) ≤ 2 * card (t.GateIdx p d) := by
      rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdense) (by positivity)
    rw [← sub_add_sub_cancel D B B']
    refine ((hd.add hb).submatrix ..).mono ?_
    rw [← add_one_mul, thin, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha.thin (by positivity)
  · rw [gauged_eq hg (B := B') (fun _ _ => by rfl), submatrix_sub, Pi.sub_apply, Pi.sub_apply, add_sub_cancel]

variable [DecidableEq r]

theorem fault_bound {f : Equiv.Perm r} (he : ∀ x, f (e x) = e (t.swap p x))
    (ha : Allowance p w) {X : Matrix r r ℂ}
    (h : Precise (faultPrecision p) (w * 2) (permMatrixHom f) X) :
    ‖X.submatrix e e - t.swapMat p ℂ‖ ≤ exp (-(M p : ℝ)) := by
  have he' : (permMatrixHom f).submatrix e e = t.swapMat p ℂ :=
    Matrix.ext fun x y => by
      simp only [submatrix_apply, target_apply, he, e.injective.eq_iff, Tiles.swapMat_apply]
  rw [← he']
  exact (h.submatrix e e.injective).symm.error.trans (Real.exp_le_exp.mpr ha.fault)

theorem win {n τ : Type} [Fintype n] {s : ℕ} {j : n ↪ Lane L}
    {views : Emb → τ → Prop} {hi : Matrix n n ℂ} {lo : τ → Matrix n n ℂ}
    {f : Equiv.Perm r}
    (hw : F.Works p w f) (ha : Allowance p w)
    (hviews : ∀ σ v, views σ v → RootI.Good σ)
    (e : t.Slot p ↪ r) (he : ∀ x, f (e x) = e (t.swap p x))
    (hdense : card r ≤ 2 * card (t.Slot p))
    (hn : ∀ x, F.Nice inclusion w (e x))
    (hr : ∀ σ, Rare (rarity L) (fun y => ¬F.Nice σ w y))
    (G : Emb → t.Pos → StageGauge L d)
    (hg : ∀ σ x, F.G σ (e x) = G σ (t.pos x))
    (hb : ∀ x, GaugeBound p (aMask p d) (G inclusion x) ∧
      GaugeBound p (cMask p d) (G inclusion x))
    (hm : ∀ z : Jump L s n, ∃ move : t.Start → t.P,
      (∃ c : ℂ, ∀ a, t.score (move a) = t.score (t.start a) + c) ∧
      (∀ a b, Displaces t p (G inclusion) (t.start a, b) (move a, b) j hi z) ∧
      ∀ σ v, views σ v → ∀ a b, ∃ z' : Jump L (s + 1) n,
        Displaces t p (G σ) (t.start a, b) (move a, b) j (lo v) z') :
    ∃ E : Exchange t p d j s hi, E.Low views lo := by
  choose move hs hhigh hlow using hm
  obtain ⟨A, H, X, hA, hH, hX, hcut, hat⟩ := hw
  let E : Exchange t p d j s hi := {
    G := G inclusion
    move := move
    X := X.submatrix e e
    gate := A.submatrix (expand e) (expand e)
    boundsA x := (hb x).1
    boundsC x := (hb x).2
    score_move := hs
    displaces := hhigh
    fault := fault_bound he ha hX
    height := (hA.submatrix _ (expand e).injective).mono ha.cost
    high := by
      rw [ideal_eq (hg _) hcut hn]
      exact (hH.submatrix (expand e) (expand e).injective).error.trans ha.error }
  refine ⟨E, fun σ v hv => ?_⟩
  obtain ⟨D, B, hD, hd, hB⟩ := hat σ (hviews σ v hv)
  obtain ⟨C, N, hf, hN, heq⟩ := low_decompose (hg σ) hd hB (hr σ) ha hdense
  refine ⟨G σ, C, N, fun z => hlow z σ v hv, hf, hN, ?_⟩
  rw [heq]
  exact (hD.submatrix (expand e) (expand e).injective).error.trans ha.error

end Frames

/-! ## Score and interior for payloads

Encode a payload as a complex number so that any non-wrapping move
by an integer vector affects the score by a constant additive change.
We use a rationally independent family for simplicity (only payload-score
injectivity would be needed).

Designate an interior for small moves. The resulting inclusion of starts
is to have very little overhead; we use rarity estimates directly to
prove this.
-/

theorem exists_marker (M : Type) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] :
    ∃ f : M →ₗ[ℤ] ℂ, Function.Injective f := by
  apply Module.Free.exists_linearMap_injective_of_rank_lt
  refine (Module.rank_lt_aleph0 _ _).trans
    (Cardinal.aleph0_lt_continuum.trans_le ?_)
  rw [← Complex.rank_rat_complex]
  exact Module.rank_top_le_rank_of_isScalarTower ..

variable {U : ℕ}

/-- Margin reserved per boundary, within a side length `U`. -/
structure Margin (U : ℕ) where
  size : ℕ
  room : size + size < U

namespace Margin

variable (b : Margin U) {D C : Type}

/-- The payload points where displacements start. -/
def Inside (a : Payload D C U) : Prop :=
  ∀ i c, (b.size : ℤ) ≤ payloadVal a i c ∧ payloadVal a i c + b.size < U

variable [NeZero U]

theorem val_cast (y : Matrix D C ℤ) (hy : ∀ i c, 0 ≤ y i c ∧ y i c < U) :
    payloadVal (y.map (Int.castRingHom (ZMod U))) = y :=
  Matrix.ext fun i c => (ZMod.val_intCast _).trans (Int.emod_eq_of_lt (hy i c).1 (hy i c).2)

theorem exists_inside : ∃ a : Payload D C U, b.Inside a := by
  let y : Matrix D C ℤ := Matrix.of fun _ _ => b.size
  have hr := b.room
  refine ⟨y.map (Int.castRingHom _), fun i c => ?_⟩
  rw [val_cast _ (by intro i c; simp [y]; omega)]
  simp [y]; omega

def move (x : Matrix D C ℤ) (a : {z : Payload D C U // b.Inside z}) : Payload D C U :=
  (payloadVal a.val - x).map (Int.castRingHom _)

theorem val_move {x : Matrix D C ℤ} (hx : ∀ i c, (x i c).natAbs ≤ b.size)
    (a : Subtype b.Inside) :
    x + payloadVal (b.move x a) = payloadVal a.val := by
  rw [move, val_cast, add_sub_cancel]
  intro i c
  have := a.property i c
  specialize hx i c
  rw [Matrix.sub_apply]
  omega

theorem rare_boundary {A : ℕ} (h : A * 2 * b.size ≤ U) :
    Rare A (fun x : ZMod U =>
      ¬ ((b.size : ℤ) ≤ x.val ∧ (x.val : ℤ) + b.size < U)) := by
  cases U with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ u =>
    change Rare A (fun x : Fin (u + 1) =>
      ¬ ((b.size : ℤ) ≤ x.val ∧ (x.val : ℤ) + b.size < (u + 1 : ℕ)))
    exact (Rare.fin_boundary h).mono fun x hx => by omega

theorem rare_outside [Fintype D] [Fintype C] {A : ℕ}
    (h : A * card D * card C * 2 * b.size ≤ U) :
    Rare A (fun a : Payload D C U => ¬b.Inside a) := by
  simp only [Inside, not_forall]
  refine Rare.exists fun i => Rare.exists fun c => ?_
  exact (((b.rare_boundary h).eval (Z := fun _ : C => ZMod U) (y := c)).eval
    (Z := fun _ : D => C → ZMod U) (y := i)).equiv Matrix.of.symm

end Margin

/-- The overhead, expressed as a ratio to the good set. -/
theorem card_overhead {P : Type} [Finite P] (good : P → Prop) {A : ℕ} {ε : ℝ}
    (h : Rare (A + 1) (fun x => ¬good x)) (he : 0 ≤ ε) (ha : 1 ≤ A * ε) :
    (Nat.card P : ℝ) ≤ Nat.card (Subtype good) * (1 + ε) := by
  classical
  let g := Nat.card (Subtype good)
  let b := Nat.card {x // ¬good x}
  have heq : Nat.card P = g + b :=
    (Nat.card_congr (Equiv.sumCompl good).symm).trans Nat.card_sum
  have h' : A * b ≤ g := by
    change (A + 1) * b ≤ Nat.card P at h
    rwa [add_one_mul, heq, add_le_add_iff_right] at h
  rw [heq, Nat.cast_add, mul_add, mul_one]
  have : (b : ℝ) ≤ g * ε :=
    calc
      _ ≤ (b : ℝ) * (A * ε) := le_mul_of_one_le_right (by positivity) ha
      _ = ((A : ℝ) * b) * ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h') he
  exact add_le_add le_rfl this

section
variable (D C : Type) [Fintype D] [Fintype C]

def marker : Matrix D C ℤ →ₗ[ℤ] ℂ := (exists_marker _).choose

theorem marker_injective : Function.Injective (marker D C) :=
  (exists_marker _).choose_spec

end

/-! ## Tiles -/

variable {V H : ℕ} [NeZero U] [NeZero V]

open Seed (Cells)

/-- Required inverse loss for converting interior to whole payload. -/
def roomFactor (L : ℕ) : ℕ := (2 ^ (L ^ 2)) ^ 50

theorem roomFactor_mul : 1 ≤ roomFactor L * lam L ^ 50 := by
  simp [roomFactor, lam, inv_pow]

/-- Schedule constraints for our atlas and tiles. -/
structure Fits (L : ℕ) (d : Type) [Fintype d]
    (b : Margin U) (V H : ℕ) (w : ℕ) : Prop where
  min : 2 ≤ V
  max : V ≤ K L (depth L)
  horizon : w < H
  rare : rarity L * m L ≤ H
  room : (roomFactor L + 1) * card (d ⊕ d) * m L * 2 * b.size ≤ U
  payload : U ^ (card (d ⊕ d) * m L) ≤ 2 ^ Pace.H L
  coarse : V ^ (card (d ⊕ d) * card (d ⊕ d)) * (V / U) ^ (card (d ⊕ d) * m L)
    ≤ 2 ^ (m L * L ^ 40)

open Position

namespace Atlas

variable {g : d → ℕ}
variable (T : Atlas (tier g) (Cells L) U V H) (b : Margin U)

def tiles : Tiles where
  P := Carrier d (Cells L) U
  D := T.Coarse
  Start := {a : Carrier d (Cells L) U // b.Inside a}
  finStart := Fintype.ofFinite _
  neStart := ⟨b.exists_inside.choose, b.exists_inside.choose_spec⟩
  start := Function.Embedding.subtype _
  score j := marker _ _ (payloadVal j)
  inj := fun _ _ he => Subtype.ext (by
    simpa only [map_payloadVal] using! congrArg (·.map (Int.castRingHom (ZMod U))) (marker_injective _ _ he))

theorem tiles_good {w : ℕ} (h : Fits L d b V H w) :
    (T.tiles b).Good L where
  payload := by
    change card (Payload (d ⊕ d) (Cells L) U) ≤ _
    rw [card_payload, Fintype.card_fin]
    exact h.payload
  coarse := T.coarse_le.trans (by rw [Fintype.card_fin]; exact h.coarse)
  full := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact card_overhead b.Inside (b.rare_outside (by rw [Fintype.card_fin]; exact h.room))
      (by unfold lam; positivity) roomFactor_mul

theorem score_move {x : Phase d (Cells L)} (hx : ∀ i c, (x i c).natAbs ≤ b.size) :
    ∃ c : ℂ, ∀ a : (T.tiles b).Start,
      (T.tiles b).score (b.move x a) = (T.tiles b).score ((T.tiles b).start a) + c := by
  refine ⟨- marker _ _ x, fun a => ?_⟩
  change marker _ _ (payloadVal (b.move x a)) = marker _ _ (payloadVal a.val) + _
  rw [← b.val_move hx a, map_add]
  abel

/-- Payload and coarse give the position. -/
def locate (x : (T.tiles b).Pos) : Label d (Cells L) V :=
  T.pack x.2 x.1

theorem locate_move {x : Phase d (Cells L)} (hx : ∀ i c, (x i c).natAbs ≤ b.size)
    (a : (T.tiles b).Start) (c : (T.tiles b).D) :
    T.locate b ((T.tiles b).start a, c) =
      reduce V (shift x) * T.locate b (b.move x a, c) :=
  (T.move_pack c (b.val_move hx a)).symm

/-- Cut to our desired four-register slot. -/
def useSlot (p : Pace L) : (T.tiles b).Slot p ↪ Ambient p d U V where
  toFun x := ((T.pack x.2.1 x.1.1, x.2.2), x.1.2)
  inj' := by
    intro x y h
    obtain ⟨h₁, h₃⟩ := Prod.mk.inj h
    obtain ⟨he, h₂⟩ := Prod.mk.inj h₁
    obtain ⟨hc, hi⟩ := T.pack_injective he
    exact Prod.ext (Prod.ext hi h₃) (Prod.ext hc h₂)

theorem swap_useSlot {p : Pace L} (x : (T.tiles b).Slot p) :
    swap T (T.useSlot b p x) = T.useSlot b p ((T.tiles b).swap p x) :=
  swap_pack T _ _ _ _

theorem slot_dense (p : Pace L) : card (Ambient p d U V) ≤ 2 * card ((T.tiles b).Slot p) := by
  simp only [Ambient, Sheet, Tiles.Slot, Tiles.Track, Tiles.Head, Fintype.card_prod]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ T.dense)).trans_eq ?_
  change 2 * (card (T.tiles b).D * card (T.tiles b).P) * card (T.tiles b).P * _ = _
  ring

end Atlas

/-! ## The exchange at a stage -/

namespace Stage

variable {K : Type} [Field K] [NumberField K] {A : Arm K d}
variable (S : Stage A L U V H) (b : Margin U)
variable {n τ : Type} [Fintype n] (s : ℕ) (j : n ↪ Lane L)
variable (views : Emb → τ → Prop) (hi : Matrix n n ℂ) (lo : τ → Matrix n n ℂ)

/-- Jump requirements on phases:
* lift each high jump to a central shift of cost at most our margin;
  the negative shift can then be used for our payload moves.
* charge any central shift of cost at most the modulus, in low charts,
  to a jump with next-stage budget.
-/
structure Jumps : Prop where
  good : ∀ σ v, views σ v → RootI.Good σ
  high : ∀ z : Jump L s n, ∃ x : Matrix d (Cells L) ℤ,
    (∀ i c, (x i c).natAbs ≤ b.size) ∧
    S.displacement inclusion x = vector j hi z
  low : ∀ σ v, views σ v → ∀ y : Matrix d (Cells L) ℤ,
    (∀ i c, (y i c).natAbs ≤ V) →
    ∃ z : Jump L (s + 1) n, S.displacement σ y = vector j (lo v) z

variable {S b s j views hi lo} {p : Pace L}

theorem exchange_exists
    (hj : S.Jumps b s j views hi lo)
    (hf : Fits L d b V H (length A S.v))
    (ha : Allowance p (length A S.v))
    (hb : S.Bounded p)
    (hsmall : S.SmallBound p)
    (hr : ∀ cmd ∈ Cmd.program A S.v, Cmd.Ready S.i p H cmd) :
    ∃ E : Exchange (S.T.tiles b) p d j s hi, E.Low views lo := by
  refine Frames.win (works_swap hf.min hf.max hsmall hr) ha hj.good
    (S.T.useSlot b p) (S.T.swap_useSlot b) (S.T.slot_dense b p)
    (fun _ => S.nice_inclusion_pack _ _ hf.horizon) ?_
    (fun σ x => S.gauge σ (S.T.locate b x)) (fun _ _ => rfl)
    (fun _ => hb _) ?_
  · intro σ
    have hr' := S.rare_not_nice σ (M := rarity L) (by rw [Fintype.card_fin]; exact hf.rare)
    refine ((hr'.fst _).fst _).mono (fun y hy hn => hy ?_)
    exact nice_mono hf.horizon.le hn
  intro z
  obtain ⟨x, hx, he⟩ := hj.high z
  let phase : Phase d (Cells L) := fromRows x 0
  have hp : ∀ i c, (phase i c).natAbs ≤ b.size := by
    rintro (i | i) c
    · exact hx i c
    · simp [phase]
  refine ⟨b.move phase, S.T.score_move b hp, ?_, ?_⟩
  · intro a c
    rw [Displaces, ← he]
    exact shift_high _ (S.T.locate_move b hp a c)
      (S.nice_inclusion_pack _ _ S.T.two_le)
      (fun i r => (hx i r).trans (by have := b.room; omega))
  · intro σ v hv a c
    obtain ⟨y, hy, he'⟩ := S.shift_low σ (aMask p d) (z := x)
      (S.T.locate_move b hp a c)
    obtain ⟨z', hz'⟩ := hj.low σ v hv y hy
    exact ⟨z', by rw [Displaces, ← hz']; exact he'⟩

end Stage

/-! ## Allowances and schedule -/

open Filter Topology

private theorem eventually_expense (L : ℕ) :
    ∀ᶠ p in fast L, expense p ≤ 2 * Loop.cost p := by
  filter_upwards [(light_little L).bound (div_pos (pow_pos (lam_pos L) 7)
    (by norm_num : (0:ℝ) < 3))] with p h
  rw [Real.norm_of_nonneg p.light_pos.le, Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  unfold expense Loop.cost
  linarith [p.light_ge_one]

theorem eventually_allowance (w : ℕ) :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, Allowance p w := by
  have h₁ : ∀ᶠ L in atTop, w * 2 * lam L ≤ 1 := by
    have : Tendsto (fun L => w * 2 * lam L) atTop (𝓝 0) := by
      simpa using (tendsto_lam.const_mul ((w : ℝ) * 2))
    exact this.eventually_le_const zero_lt_one
  have h₂ : ∀ᶠ L in atTop, (m L : ℝ) ^ 30 + 1 ≤ (lam L)⁻¹ ^ 3 := by
    have : Tendsto (fun L => lam L * (m L : ℝ) ^ 30 + lam L) atTop (𝓝 0) := by
      simpa using (lam_small 30).add tendsto_lam
    filter_upwards [this.eventually_le_const zero_lt_one] with L h
    have hi : 1 ≤ (lam L)⁻¹ := (one_le_inv₀ (lam_pos L)).mpr (lam_le_one L)
    refine le_trans ?_ (le_self_pow₀ hi (by decide))
    rwa [← one_div, le_div_iff₀' (lam_pos L), mul_add, mul_one]
  filter_upwards [h₁, h₂, tendsto_R.eventually_ge_atTop (w + 1)] with L hw hl hR
  filter_upwards [eventually_expense L, (tendsto_M L).eventually_ge_atTop w] with p he hm
  have hp := (lam_pos L).le
  have bound (x : ℝ) (hx : 0 ≤ x) :
      w * (2 * (lam L ^ 7 * x)) ≤ lam L ^ 6 * x := by
    rw [show w * (2 * (lam L ^ 7 * x)) = (w * 2 * lam L) * (lam L ^ 6 * x) from by ring]
    exact mul_le_of_le_one_left (by positivity) hw
  have hc : w * expense p ≤ gateBudget p :=
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans (bound _ (by positivity))
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · have hcn : w * expense p ≤ p.N := hc.trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
      (pow_le_one₀ hp (lam_le_one L)))
    rw [gateError, Real.exp_le_exp, precision]
    linarith only [hcn, mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg p.N)]
  · rw [faultPrecision]; linarith [show (w : ℝ) ≤ M p from by exact_mod_cast hm]
  · intro i
    apply Nat.le_floor
    rw [addition, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Nat.cast_mul, Nat.cast_add,
      ← two_mul, Loop.allowance]
    calc
      _ ≤ w * (2 * (lam L ^ 7 * (p.D i : ℝ))) := by
        gcongr; exact Nat.floor_le (by positivity)
      _ ≤ _ := (bound _ (by positivity)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp (lam_le_one L) (by decide))
          (by positivity))
  · rw [mul_right_comm, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith [show (w : ℝ) + 1 ≤ R L from by exact_mod_cast hR]

private theorem rarity_bound (L : ℕ) :
    rarity L ≤ (2 ^ R L) ^ 400 := by
  rw [rarity, Nat.ceil_le, ← pow_mul, show R L * 400 = 2 * (200 * R L) by ring, pow_mul]
  push_cast
  rw [show 200 * (R L : ℝ) = ((200 * R L : ℕ) : ℝ) * 1 by simp, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_three.le.trans (by norm_num)) _

/-- We may absorb `roomFactor`, one cell count, and constants into `2 ^ R L`. -/
private theorem eventually_room (c : ℕ) :
    ∀ᶠ L in atTop, (roomFactor L + 1) * m L * c ≤ 2 ^ R L := by
  filter_upwards [eventually_ge_atTop 100, tendsto_m.eventually_ge_atTop c]
    with L hL hc
  have hj : 1 ≤ roomFactor L := Nat.succ_le_of_lt (by unfold roomFactor; positivity)
  calc
    _ ≤ roomFactor L * 2 * m L * m L := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hc
    _ ≤ _ := by
      rw [roomFactor, m, ← pow_mul, ← pow_succ, ← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have h : 0 < L := by omega
      refine le_trans ?_ (show L ^ 3 ≤ R L from Nat.pow_le_pow_right h (by decide))
      have : L ≤ L ^ 2 := Nat.le_self_pow (by decide) _
      rw [pow_succ _ 2]
      exact le_trans (by omega) (Nat.mul_le_mul_left _ hL)

private theorem eventually_K_bound :
    ∀ᶠ L in atTop, K L (depth L) ≤ 2 ^ m L := by
  filter_upwards [Kbits_upper, eventually_ge_atTop 4] with L hk hL
  rw [K_eq]
  apply Nat.pow_le_pow_right (by decide)
  have h : 0 < L := by omega
  apply Nat.le_of_mul_le_mul_right _ (r_pos h)
  calc
    _ ≤ 4 * m L * L ^ 2 := hk _ le_rfl
    _ = m L * (4 * L ^ 2) := by ring
    _ ≤ m L * (L ^ 3 * L ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hL.trans (Nat.le_self_pow (by decide) _)))
    _ = m L * Pace.r L := by rw [← pow_add]; rfl

private theorem eventually_space (a k : ℕ) :
    ∀ᶠ L in atTop,
      (2 ^ m L) ^ (k * m L) ≤ 2 ^ Pace.H L ∧
      (2 ^ m L) ^ (k * k) * ((2 ^ R L) ^ a) ^ (k * m L) ≤ 2 ^ (m L * L ^ 40) := by
  filter_upwards [eventually_ge_atTop (k * k + a * k), eventually_ge_atTop k,
    eventually_gt_atTop 0] with L hL hk h
  constructor
  · rw [← pow_mul, mul_comm k, ← mul_assoc, ← sq]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (hk.trans (Nat.le_self_pow (by decide) _)))
  · rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ ≤ m L * ((k * k + a * k) * R L) := by
        rw [add_mul, mul_add]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (R_pos h)))
          (by apply le_of_eq; ring)
      _ ≤ m L * (L * L ^ 20) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hL)
      _ ≤ _ := by rw [← pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (by decide))

set_option exponentiation.threshold 512 in
/-- Choose side lengths, margins, planning horizon, and a tiling.
`c` handles constant factors in both jump directions; `duty` is the
loop availability exponent; `w` the protocol length. -/
theorem eventually_fits (g : d → ℕ) (c duty w : ℕ) :
    ∀ᶠ L in atTop, ∀ s < depth L,
      ∃ (U V H : ℕ) (_ : NeZero U) (_ : NeZero V) (b : Margin U),
        Nonempty (Atlas (tier g) (Cells L) U V H) ∧ Fits L d b V H w ∧
        c * K L s ≤ b.size ∧ c * V ≤ K L (s + 1) ∧ 2 ^ (duty * R L) ≤ H := by
  let k := card (d ⊕ d)
  let e := duty + 402
  let a := AGL.Tiling.exponent k e
  have ht : Tendsto (fun L => (2 : ℕ) ^ R L) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp tendsto_R
  filter_upwards [eventually_ge_atTop (1 + 1 + a), eventually_room (k * 2 * c),
    ht.eventually_gt_atTop (c + c), ht.eventually_gt_atTop w,
    eventually_K_bound, eventually_space a k] with L hL hroom hc hw hK hs
  let B := 2 ^ R L
  have hm : m L ≤ B := Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _)
  have hB : 2 ≤ B := Nat.one_lt_two_pow (R_pos (by omega : 0 < L)).ne'
  let H := B ^ e
  intro s hstage
  let U := B * K L s
  let V := U * B ^ a
  have hp : 0 < B := by omega
  have hBU : B ≤ U := Nat.le_mul_of_pos_right _ (K_pos ..)
  have hUV : U ≤ V := Nat.le_mul_of_pos_right _ (pow_pos hp _)
  have hU : 0 < U := hp.trans_le hBU
  have : NeZero U := ⟨hU.ne'⟩
  have : NeZero V := ⟨(hU.trans_le hUV).ne'⟩
  have hV : B * V ≤ K L (s + 1) := by
    rw [K_succ, mul_comm L, pow_mul]
    calc
      _ = K L s * B ^ (1 + 1 + a) := by dsimp [V, U]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hL)
  have hmax : V ≤ K L (depth L) :=
    (Nat.le_mul_of_pos_left V hp).trans (hV.trans (K_mono L hstage))
  let b : Margin U := ⟨c * K L s, by
    rw [← add_mul]; exact Nat.mul_lt_mul_of_pos_right hc (K_pos ..)⟩
  have hsize : 2 * card (Cells L) ≤ H := by
    rw [Fintype.card_fin]
    refine (Nat.mul_le_mul hB hm).trans ?_
    rw [← sq]
    exact Nat.pow_le_pow_right hp (by omega)
  have hduty : 2 ^ (duty * R L) ≤ H := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_right hp (by omega)
  refine ⟨U, V, H, inferInstance, inferInstance, b,
    Atlas.exists_atlas _ _ hB hsize (dvd_refl V), ?_, le_rfl,
    le_trans (Nat.mul_le_mul_right V (show c ≤ B by omega)) hV, hduty⟩
  refine {
    min := hB.trans (hBU.trans hUV)
    max := hmax
    horizon := hw.trans_le (Nat.le_self_pow (by omega) _)
    rare := ?_
    room := ?_
    payload := (Nat.pow_le_pow_left (hUV.trans (hmax.trans hK)) _).trans hs.1
    coarse := ?_ }
  · refine (Nat.mul_le_mul (rarity_bound L) hm).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hp (by omega)
  · refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ hroom)
    dsimp [b, k]; ring
  · rw [show V / U = B ^ a from Nat.mul_div_cancel_left _ hU]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hmax.trans hK) _)).trans hs.2

/-! ## General exchange theorem -/

variable {F n τ : Type} [Field F] [NumberField F] [Fintype n]
variable {i : RootI F} {A : Arm F d}
variable {views : Emb → τ → Prop} {hi : Matrix n n ℂ} {lo : τ → Matrix n n ℂ}

/-- The exchange conclusion, given suitable covectors (`outer`) satisfying
the jump rule. The hypothesis asks only for some constant relating sizes of
phase displacements and jump lengths:

* At high, integral jumps have integral phase realizations at most a constant
  times as large.
* At low, integral phase displacements have integral jump realizations at
  most a constant times as large.

Indeed it suffices to check this on the indicated boxes (with those relations
between box scales). -/
theorem admitsSwap_of_jump (hl : A.Lifted Loop.GatePrimitives i)
    (v : InfinitePlace F) (c : ℕ)
    (hj : ∀ {L s U V H : ℕ} [NeZero V] (b : Margin U)
        (T : Atlas (tier A.grade) (Cells L) U V H),
      c * K L s ≤ b.size → c * V ≤ K L (s + 1) →
      ∀ j : n ↪ Lane L, ∃ outer,
        Stage.Jumps (A := A) ⟨i, v, T, outer⟩ b s j views hi lo) :
    AdmitsSwap d views hi lo := by
  obtain ⟨duty, hduty⟩ := Cmd.eventually_list_ready hl (Cmd.program A v)
  filter_upwards [eventually_fits A.grade c duty (length A v), eventually_allowance (length A v),
    hduty] with L hfit ha hr
  intro s hs
  obtain ⟨U, V, H, _, _, b, ⟨T⟩, hf, hhi, hlo, hH⟩ := hfit s hs
  refine ⟨T.tiles b, T.tiles_good b hf, eventually_all.mpr fun j => ?_⟩
  obtain ⟨outer, hjump⟩ := hj b T hhi hlo j
  let S : Stage A L U V H := ⟨i, v, T, outer⟩
  filter_upwards [ha, hr, S.eventually_bounded, S.eventually_smallBound]
    with p ha hr hb hsmall
  exact Stage.exchange_exists (S := S) hjump hf ha hb hsmall (hr H hH)

end OAI.NumberTheory.Transcendence.CurvePeriods.Swap
