module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.AbsoluteGauge
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ScaleBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core

/-!
# Calibration
Comparing a shifted center to the same vector of steps, even
at slightly perturbed cuts on the individual real wires.

Adapting also FlagInterpolation.Sockets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

open FullBand

variable [Digit] {Ω I : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}
variable [Fintype I] [DecidableEq I]

omit [Fintype I] [Digit] in
private lemma reindex_z (z : I → ℝ) :
    let g := (blockDiagonal fun i => z i • (1 : Matrix Unit Unit ℝ)).submatrix Prod.swap Prod.swap
    let e := Equiv.prodPUnit I
    diagonal z = Matrix.reindex e e g := by
  ext i j
  simp [Matrix.reindex_apply, diagonal_apply, blockDiagonal_apply]

section
variable [StateSpace.ActBlockLaw]

lemma act_diagonal_family_pad {A : Arena} [A.FlagInterpolation] [A.Fold] (x : I → StateSpace A t Unit)
    {z : I → ℝ} (hz : ∀ i, z i ≠ 0) :
    (StateSpace.family x).act (diagonal z) = StateSpace.family fun i => (x i).act (z i • 1) := by
  unfold StateSpace.family
  rw [reindex_z, StateSpace.act_reindex, StateSpace.act_pile]
  · simp [hz]
  · rw [← Matrix.det_reindex_self (Equiv.prodPUnit I), ← reindex_z]
    simp [hz, Finset.prod_eq_zero_iff]

-- As in FlagInterpolation.Plugs (see there).
lemma act_diagonal_family [Core] (x : I → FullBand B t Unit)
    {z : Ω → I → ℝ} (hz : ∀ᶠ ω in B.U, ∀ i, z ω i ≠ 0) :
    (family x).act (fun ω => diagonal (z ω)) =
      family fun i => (x i).act (fun ω => z ω i • 1) := by
  have hd : ∀ᶠ ω in B.U, IsUnit (diagonal (z ω)) :=
    hz.mono fun ω h => by simp [isUnit_iff_isUnit_det,h,Finset.prod_eq_zero_iff]
  have hu (i) : ∀ᶠ ω in B.U, IsUnit (z ω i • (1 : Matrix Unit Unit ℝ)) :=
    hz.mono fun ω h => by simp [isUnit_iff_isUnit_det,h]
  exact ((BandFamily.Shows.family fun i => (x i).shows).act hd).eq_of_eventuallyEq
    (BandFamily.Shows.family fun i => (x i).shows.act (hu i)) (hz.mono fun _ h => act_diagonal_family_pad _ h)

variable [ThermalInput]

def jolt (c : Ω → I → ℤ) (x : FullBand B t I) : FullBand B t I :=
  x.act fun ω => diagonal fun i => tick (c ω i)

lemma jolt_congr {x : FullBand B t I} (h : x.StepAt 0) {c d : Ω → I → ℤ}
    (hd : ∀ i, B.coord (fun ω => c ω i) = B.coord (fun ω => d ω i)) :
    jolt c x = jolt d x := by
  obtain ⟨z,g,m⟩ := exists_stepAt (B := B) (t := t) (I := Unit) 0
  have nz (e : Ω → I → ℤ) : ∀ᶠ ω in B.U, ∀ i, tick (e ω i) ≠ 0 :=
    .of_forall fun _ _ => (tick_pos _).ne'
  have q : x = family fun _ => z := h.uniq (StepAt.family fun _ => g)
  let v (e : Ω → I → ℤ) := family fun i => z.act (fun ω => tick (e ω i) • 1)
  have u (e) : jolt e x = v e :=
    q ▸ act_diagonal_family _ (nz e)
  refine (u c).trans (Eq.trans ?_ (u d).symm)
  unfold v
  refine congrArg _ (funext fun i => ?_)
  have r (e : Ω → I → ℤ) : ∀ᶠ ω in B.U, tick (e ω i) ≠ 0 :=
    (nz e).mono fun _ n => n i
  refine (m.real_scalar _ (r c)).trans (Eq.trans (m.dial_eq ?_) (m.real_scalar _ (r d)).symm)
  simp only [Real.norm_eq_abs, abs_of_pos (tick_pos _), Digit.log_tick_eq]
  exact hd i

variable [StateSpace.IntegerLaw] [StateSpace.UniformTailLaw] [AmbientSpace.AmbientLaw] [AmbientSpace.StepLaw] [StateSpace.CoreLaw]

omit [StateSpace.ActBlockLaw] in
lemma jolt_step {x : FullBand B t I} (h : x.StepAt 0) (c : Ω → I → ℤ) (J : Ω → DigitBand I) :
    ((jolt c x).restrict J).rep.sq
      (fun ω => (J ω).steps (B.arena ω) t (c ω)) = 0 := by
  obtain ⟨r,a,s,p⟩ := h
  let d := fun ω => diagonal fun i => tick (c ω i)
  have u : ∀ᶠ ω in B.U, IsUnit (d ω) :=
    .of_forall fun ω => by
      simp [d, isUnit_iff_isUnit_det, Finset.prod_eq_zero_iff, (tick_pos _).ne']
  have f := (s.act u).restrict J
  refine Raw.sq_trans ((Obj.shows _ |>.sq_eq f).trans (Obj.sq_self _)) ?_
  obtain ⟨K,k⟩ := StateSpace.tail_bounds (ι := I) t.width a
  refine le_antisymm (le_trans ?_ (B.eval_const (K^2)).le) (Raw.sq_ge_zero ..)
  refine B.eval_mono (p.mono fun ω b => pow_le_pow_left₀ dist_nonneg ?_ 2)
  have e := StateSpace.ticks_step (c ω) (r ω) 0
  rw [zero_add] at e
  dsimp only
  rw [← AmbientSpace.restrict_steps]
  exact (AmbientSpace.dist_restrict _ (StateSpace.lives (StateSpace.act (d ω) (r ω))) (AmbientSpace.steps_lives _)).trans
    (e.le.trans ((k le_rfl).2 b.low b.high))

end

variable [ThermalInput]

namespace Station

variable {S : Station B t} {P : PairGauge} {σ : ℕ → ℝ} {M : ℕ} {H : Ω → Region} {L : Lamp B t}

def train (S : Station B t) (w : I → ℤ) (ω : Ω) (i : I) : ℤ :=
  offset (S.K.height ω) (w i)

section
omit [B.VanishingBatch] [Fintype I] [DecidableEq I]

lemma Pitched.train_coord (h : S.Pitched P σ) (w : I → ℤ) (i : I) :
    B.coord (fun ω => S.train w ω i) = algebraMap ℝ _ (-(w i : ℝ) / 2) :=
  rung_at (offset_at h.trace _)

lemma Pitched.allowance (h : S.Pitched P σ) {w : I → ℤ} (hw : InScale M w) :
    Allowance B (S.train w) (M+1) := by
  intro i
  have a : -(M:ℝ) ≤ w i := by exact_mod_cast (hw i).1
  have b : (w i:ℝ) ≤ M := by exact_mod_cast (hw i).2
  change _ ≤ B.coord _ ∧ B.coord _ ≤ _
  rw [h.train_coord, ← map_neg]
  exact ⟨algebraMap_mono _ (by linarith), algebraMap_mono _ (by linarith)⟩

omit [ThermalInput] in
lemma wide_window (w : Wide B S.N M H) : S.Window (M+1) H := by
  rw [Window, ← add_assoc]
  exact w

end

lemma Pitched.train_resolved (h : S.Pitched P σ) {w : I → ℤ} (hw : InScale M w)
    (wh : Wide B S.N M H) :
    ((S.bottom I).wire (cart (S.train w))).Resolved ((S.top I).wire (cart (S.train w))) H :=
  h.cart_resolved (h.allowance hw) (wide_window wh)

lemma Pitched.train_length (h : S.Pitched P σ) (w : I → ℤ) (x : ComplexBand B t I) :
    (x.wire (cart (S.train w))).length =
      x.length - algebraMap ℝ _ (t.width * ∑ i, (w i : ℝ)) := by
  let y : I → _ := fun _ => S.W.node (0,0)
  have p := length_wire (cart_units (S.train w)) (cfamily y)
  rw [cart_family, length_cfamily, length_cfamily] at p
  rw [length_wire (cart_units _), sub_eq_add_neg]
  congr 1
  apply add_left_cancel
  rw [← p, Finset.mul_sum, map_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slot_length, h.train_coord, ← map_mul, ← map_neg]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_unit,
    Fintype.card_bool, one_mul, Nat.cast_ofNat]
  exact congrArg (fun r => (y i).length + algebraMap ℝ _ r) (by ring)

/-- Length data in moving coordinates. -/
structure Across (S : Station B t) (L : Lamp B t) : Prop where
  unwrap {I : Type} [Fintype I] [DecidableEq I] {X : Pack B.U I} (h : X.Valid S.N) :
    ∃ x, S.Inside x ∧ L.state X = x.wire (cart (S.train X.wt)) ∧
      x.length = algebraMap ℝ _ (t.width * (L.form X + ∑ i, (X.wt i : ℝ)))
  center {I : Type} [Fintype I] [DecidableEq I] (w : I → ℤ) :
    L.state (.one w (std 0)) = (S.heart I).wire (cart (S.train w))

namespace Across

variable (a : S.Across L)
include a

lemma tunnel {X : Pack B.U I} (hX : X.Valid S.N) :
    L.state X ∈ Set.Icc ((S.bottom I).wire (cart (S.train X.wt)))
      ((S.top I).wire (cart (S.train X.wt))) := by
  obtain ⟨_,p,e,_⟩ := a.unwrap hX
  rw [e]
  exact cart_in p _

omit [DecidableEq I] in
lemma loaded (h : S.GaugeStepEstimate P σ) {X : Pack B.U I} (hX : X.Valid S.N) (hw : InScale M X.wt) :
    UniformBandBounds (L.state X) (horizon S.N M) := by
  classical
  obtain ⟨_,p,e,_⟩ := a.unwrap hX
  rw [e, horizon, add_assoc]
  exact h.cart_loaded (h.allowance hw) p

omit [DecidableEq I] in
lemma band_pair (h : S.Pitched P σ) {X Y : Pack B.U I}
    (hX : X.Valid S.N) (hY : Y.Valid S.N) (hw : X.wt = Y.wt)
    (hx : InScale M X.wt) (wh : Wide B S.N M H) :
    L.obj H X ⊓ L.obj H Y = (L.state X ⊓ L.state Y).onBand H ∧
    L.obj H X ⊔ L.obj H Y = (L.state X ⊔ L.state Y).onBand H := by
  classical
  have r := h.train_resolved hx wh
  have x := a.tunnel hX
  have y := a.tunnel hY
  rw [← hw] at y
  exact ⟨(r.inf x y).symm, (r.sup x y).symm⟩

omit [DecidableEq I] in
lemma length (h : S.Pitched P σ) {X : Pack B.U I} (hX : X.Valid S.N) :
    (L.state X).length = algebraMap ℝ _ (t.width * L.form X) := by
  classical
  obtain ⟨_,_,e,g⟩ := a.unwrap hX
  rw [e, h.train_length, g, ← map_sub, mul_add, add_sub_cancel_right]

lemma ranged [StateSpace.ActBlockLaw] [StateSpace.IntegerLaw] [StateSpace.UniformTailLaw] [StateSpace.CoreLaw]
    [AmbientSpace.AmbientLaw] [AmbientSpace.StepLaw] (h : S.GaugeStepEstimate P σ) : L.Ranged S.N where
  maxwell {I} _ X hX := by
    classical
    let := Fintype.ofFinite I
    obtain ⟨_,p,e,_⟩ := a.unwrap hX
    rw [e]
    exact p.mx.wire (cart_units _)
  band _ _ := band_onBand ..
  length {I} _ X H _ hX hb wh := by
    change (L.state X).gain H = _
    rw [a.loaded h hX hb H wh.1 wh.2, a.length h.toPitched hX]
    simp only [show ceilR B H = B.coordHi H from rfl, map_mul, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_bool, map_natCast, Nat.cast_mul, Nat.cast_ofNat, map_ofNat]
    ring
  cold {I} _ _ _ _ hX hb hc :=
    letI := Fintype.ofFinite I; (a.loaded h hX hb).cold h.trace hc
  warm {I} _ _ _ _ hX hb hc :=
    letI := Fintype.ofFinite I; (a.loaded h hX hb).warm h.trace hc
  mark {I} _ w H d hd := by
    classical
    let := Fintype.ofFinite I
    let c (ω) (i : I × Bool) := -S.train w ω i.1
    rw [Lamp.obj, a.center, cart_act]
    change ((jolt c (S.heart I)).onBand H).rep.sq _ = _
    rw [jolt_congr (d := d) h.heart_step]
    · exact jolt_step h.heart_step d _
    intro i
    unfold c
    rw [B.coord_neg, h.train_coord, ← map_neg, neg_div, neg_neg]
    exact (rung_at (hd i)).symm

end Across
end Station
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
