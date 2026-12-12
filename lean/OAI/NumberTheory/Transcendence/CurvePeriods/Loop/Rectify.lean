module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Loop.Endpoint
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor

/-!
# Correcting the loop gate

Patch both endpoints of the sandwich. Also tune factors of the low
rank correction furnished by the arc property. This gives an
arithmetic matrix approximating the desired model at high with no
rank cost. At other embeddings it costs twice the rank, and we
ensure global house and denominator bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

open Topology MatrixApprox

section Tune

variable {U V : Type*} {b e r : ℝ}

lemma lim_mul {W : Type*} [Fintype V] {A : Matrix U V ℂ} {B : Matrix V W ℂ}
    {X : ℕ → Matrix U V ℂ} {Y : ℕ → Matrix V W ℂ}
    (hX : Tendsto X atTop (𝓝 A)) (hY : Tendsto Y atTop (𝓝 B)) :
    Tendsto (fun s => X s * Y s) atTop (𝓝 (A * B)) :=
  ((continuous_fst.matrix_mul continuous_snd).tendsto (A,B)).comp (hX.prodMk_nhds hY)

private lemma tuneMat {X : Matrix U V ℂ} (hb : 0 ≤ b) (hX : MatSmall b X) :
    ∃ A : ℕ → Matrix U V qbar, Tendsto (fun s => (A s).map inc) atTop (𝓝 X) ∧
      (∀ s, Paid 0 (A s)) ∧
      ∀ s (σ : qbar →+* ℂ), MatSmall (b + 2) ((A s).map σ) :=
  ⟨fun s => X.map (tuned s),
    tendsto_matrix_iff.mpr (fun u v => tuned_limit (X u v)),
    fun _ => Paid.integral (fun _ _ => tuned_integral ..),
    fun s σ u v => tuned_small s hb (hX u v) σ⟩

variable [Fintype U] [Fintype V]

private lemma tuneRank {X : Matrix U V ℂ} (hb : 1 ≤ b)
    (hU : (Fintype.card U : ℝ) ≤ exp b)
    (hX : MatSmall (3*b) X) (hr : LowRank r X) :
    ∃ A : ℕ → Matrix U V qbar, Tendsto (fun s => (A s).map inc) atTop (𝓝 X) ∧
      ∀ s, Paid 0 (A s) ∧ LowRank r (A s) ∧
        ∀ σ : qbar →+* ℂ, MatSmall (10*b) ((A s).map σ) := by
  obtain ⟨Y,Z,h,hY,hZ⟩ := factor_small (p := Fin X.rank) hX (by simp)
  obtain ⟨D,hD,dD,hD'⟩ := tuneMat (by positivity) hY
  obtain ⟨E,hE,dE,hE'⟩ := tuneMat le_rfl hZ
  have hlog : Real.log (Fintype.card (Fin X.rank)) ≤ b := by
    apply log_card_le (by positivity)
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr X.rank_le_card_height).trans hU
  refine ⟨fun s => D s * E s, ?_, fun s =>
    ⟨((dD s).mul (dE s)).mono (by simp), (LowRank.mul ..).mono (by rwa [Fintype.card_fin]),
    fun σ => ?_⟩⟩
  · simpa only [Matrix.map_mul, h] using lim_mul hD hE
  · rw [Matrix.map_mul]
    exact ((hD' s σ).mul (hE' s σ)).mono (by linarith only [hlog, hb])

/-- Remove the rank error at one embedding. -/
lemma correctRank {X : ℕ → Matrix U V qbar} {C N : Matrix U V ℂ}
    (hb : 1 ≤ b) (he : e ≤ b) (hU : (Fintype.card U : ℝ) ≤ exp b)
    (hX : Tendsto (fun s => (X s).map inc) atTop (𝓝 C))
    (hC : MatSmall b C) (hN : MatSmall b N) (h : Near r e C N) :
    ∃ s, ∃ A : Matrix U V qbar,
      MatSmall (e+1) ((X s + A).map inc - N) ∧ Paid 0 A ∧ LowRank r A ∧
      ∀ σ : qbar →+* ℂ, MatSmall (10*b) (A.map σ) := by
  obtain ⟨R,hr,hE⟩ := h.symm
  have hR : MatSmall (3*b) R := by
    rw [← sub_sub_cancel (N-C) R]
    exact ((hN.sub hC).sub hE).mono
      (by rw [max_self, max_eq_left (by linarith only [he])]; linarith only [hb])
  obtain ⟨A,lim,hA⟩ := tuneRank hb hU hR hr
  obtain ⟨s, hs⟩ := ((hX.add lim).eventually (Metric.ball_mem_nhds _ (Real.exp_pos e))).exists
  rw [dist_eq_norm] at hs
  refine ⟨s, A s, ?_, hA s⟩
  rw [Matrix.map_add _ (map_add inc)]
  have := (MatSmall.of_op hs.le).sub hE
  rwa [max_self, show ∀ Z, Z - (C + R) - (N - C - R) = Z - N by intro Z; abel] at this

end Tune

section Helpers

variable {U V W : Type*} (S : Type*) [DecidableEq S]

lemma paidLast {b : ℝ} {X : Matrix (U × V) (U × V) qbar} (hX : Paid b X) :
    Paid b (onLast S X) := by
  refine hX.transport _ (fun u v => ?_)
  rw [onLast_apply]; split
  · exact Or.inr ⟨_,_,rfl⟩
  · exact Or.inl rfl

lemma paidSides {b : ℝ} {X : Matrix (U × V) (U × W) qbar} (hX : Paid b X) :
    Paid b (onSides S X) := by
  refine hX.transport _ (fun u v => ?_)
  rw [onSides_apply]; split
  · exact Or.inr ⟨_,_,rfl⟩
  · exact Or.inl rfl

lemma smallLast {b : ℝ} {X : Matrix (U × V) (U × V) ℂ} (hX : MatSmall b X) :
    MatSmall b (onLast S X) := by
  intro u v
  rw [onLast_apply]; split
  · exact hX ..
  · rw [norm_zero]; positivity

lemma limLast {X : ℕ → Matrix (U × V) (U × V) ℂ} {Y}
    (h : Tendsto X atTop (𝓝 Y)) :
    Tendsto (fun s => onLast S (X s)) atTop (𝓝 (onLast S Y)) := by
  rw [tendsto_matrix_iff] at h ⊢
  intro u v
  simp only [onLast_apply]
  split
  · exact h ..
  · exact tendsto_const_nhds

lemma op_pay [Fintype U] [Fintype V] {a b c : ℝ} {X : Matrix U V ℂ}
    (hX : MatSmall a X) (hV : (Fintype.card V : ℝ) ≤ exp b) (h : b+a ≤ c) :
    ‖X‖ ≤ exp c :=
  hX.op.trans ((mul_le_mul_of_nonneg_right hV (Real.exp_pos a).le).trans
    (by rwa [←Real.exp_add, Real.exp_le_exp]))

lemma factorsLow {U V : Type} [Fintype U] [Fintype V]
    {X : Matrix U V ℂ} {r : ℝ} (h : LowRank r X) : Factors r X :=
  ⟨Fin X.rank, inferInstance, by rwa [Fintype.card_fin], factor_rank X⟩

end Helpers

/-! ## Rectangular gate on primitive sheets -/

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
variable {L : ℕ} {p : Pace L}

abbrev Nodes (p : Pace L) (ι Y : Type) [Fintype ι] [DecidableEq ι] (V n : ℕ) :=
  (Sheet ι V × Clk p Y) × Fin n

abbrev Panel (p : Pace L) (ι Y : Type) [Fintype ι] [DecidableEq ι] (V n : ℕ) :=
  Matrix (Nodes p ι Y V (M p)) (Nodes p ι Y V n)

open Curves in
def Menu (t : Transition ι) (w : Poly ι (Clk p Y))
    (V c n : ℕ) [NeZero V] (σ : GQ) : Submodule ℂ (Panel p ι Y V n ℂ) :=
  Continuation.allowed (M p) n (simultaneous t σ V w ''
    {z | z ∈ t.moves σ ∧ IsSmall (cap L c) z})

def dress {V n : ℕ} [NeZero V]
    (D : Matrix (Local p Y (M p)) (Local p Y (M p)) ℂ)
    (X : Panel p ι Y V n ℂ) (E : Matrix (Local p Y n) (Local p Y n) ℂ) :
    Panel p ι Y V n ℂ :=
  onLast (Sheet ι V) D * X * onLast (Sheet ι V) E

open Curves in
structure Rect (t : Transition ι) (w : Poly ι (Clk p Y))
    (V c n : ℕ) [NeZero V] where
  ge : M p ≤ n
  mat : Panel p ι Y V n qbar
  paid : Paid (cost p) mat
  house (σ : GQ) : t.valid σ → ‖mat.map (emb σ)‖ ≤ exp (cost p)
  model : Panel p ι Y V n ℂ
  high : model ∈ Menu t w V c n 1
  fault :
    ‖Continuation.cut 0 model -
      simultaneous t 1 V w t.target ⊗ₖ (1 : Matrix (Fin (M p)) (Fin (M p)) ℂ)‖ ≤
      exp (-5 * M p)
  precise : ‖mat.map inc - model‖ ≤ noise p
  low (σ : GQ) : t.valid σ →
    ∃ X ∈ Menu t w V c n σ, ∃ D E Z, Okay D ∧ Okay E ∧
      Factors (exp (-200 * R L) * Fintype.card (Nodes p ι Y V (M p))) Z ∧
      ‖mat.map (emb σ) - (dress D X E + Z)‖ ≤ noise p

variable {t : Transition ι} {h h' : Hol ι} {w : Poly ι (Clk p Y)}
variable {V c n : ℕ} [NeZero V] {q : ℝ}

structure Patches (C : Panel p ι Y V n qbar) where
  val : ℕ → Panel p ι Y V n qbar
  paid (s) : Paid (3 * fee p) (val s)
  limit : Tendsto (fun s => (val s).map inc) atTop (𝓝 (C.map inc))
  dressed (s) (σ : GQ) : ∃ D E, Okay D ∧ Okay E ∧
    (val s).map (emb σ) = dress D (C.map (emb σ)) E

lemma patch_sandwich {F : Matrix (Sheet ι V × Fin (M p)) (Sheet ι V × Fin n) qbar}
    (hF : Paid (fee p) F) (a : Patch (jetMat (M p) (run w h'))) (b : Patch (jetMat n (run w h))) :
    Nonempty (Patches (sandwich w h h' F)) := by
  refine ⟨fun s => onLast _ (a.val s) * onSides _ F * onLast _ (b.val s),
    fun s => ?_, ?_, fun s σ => ?_⟩
  · refine (((paidLast _ (a.paid s)).mul (paidSides _ hF)).mul (paidLast _ (b.paid s))).mono ?_
    exact le_of_eq (by ring)
  · simp only [sandwich, Matrix.map_mul, map_onLast]
    exact lim_mul (lim_mul (limLast _ a.limit) tendsto_const_nhds) (limLast _ b.limit)
  · obtain ⟨D,hD,eD⟩ := a.left s (emb σ)
    obtain ⟨E,hE,eE⟩ := b.right s (emb σ)
    exact ⟨D,E,hD,hE, by simp only [dress,sandwich,Matrix.map_mul,map_onLast,eD,eE,
      onLast_mul,Matrix.mul_assoc]⟩

omit [DecidableEq Y] in
lemma Schedule.card (hp : Schedule p ι Y V c q) (hn : n ≤ c * M p) :
    (Fintype.card (Nodes p ι Y V n) : ℝ) ≤ exp (M p) := by
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (Nat.cast_nonneg _)).trans hp.volume

omit [DecidableEq Y] in
lemma Schedule.card' (hp : Schedule p ι Y V c q) (hn : n ≤ c * M p) :
    (Fintype.card (Nodes p ι Y V n) : ℝ) ≤ exp (fee p) :=
  (hp.card hn).trans (Real.exp_le_exp.mpr hp.m_ok)

/-- Scalar model data we need at one embedding, recast with the scheduled margins. -/
private def quota (p : Pace L) (ι Y : Type) [Fintype ι] [DecidableEq ι] [Fintype Y]
    (V : ℕ) [NeZero V] : ℝ :=
  Fintype.card (Nodes p ι Y V (M p)) / (rate L : ℝ)

open Curves in
private structure View (t : Transition ι) (w : Poly ι (Clk p Y)) (c : ℕ) (σ : GQ)
    (C : Panel p ι Y V n ℂ) where
  model : Panel p ι Y V n ℂ
  mem : model ∈ Menu t w V c n σ
  small : MatSmall (fee p) C
  bound : MatSmall (fee p) model
  near : Near (quota p ι Y V) (-((rate L : ℝ) * M p)) C model
  fault : σ = 1 → ‖Continuation.cut 0 model -
      simultaneous t σ V w t.target ⊗ₖ (1 : Matrix (Fin (M p)) (Fin (M p)) ℂ)‖ ≤
      exp (-5 * M p)

private lemma view_sandwich (hp : Schedule p ι Y V c q)
    (hw : Test t.grade (probe p) w) (ht : t.delta = 0)
    (x : Realization t h h' 10 c V (rate L) (M p)) (σ : GQ) (hσ : t.valid σ) :
    Nonempty (View t w c σ ((sandwich w h h' x.F).map (emb σ))) := by
  obtain ⟨g,hg,hs,_,X,hX,hb,hf,hn⟩ :=
    x.model σ (probe_pos p) hp.probe_ok hw hσ hp.fast_enough le_rfl
  refine ⟨X, hX, hs.mono hp.cm_ok, hb.mono hp.cm_ok, ?_, fun h1 => ?_⟩
  · rwa [quota, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  · rw [ht, map_zero, hg h1] at hf
    refine op_pay hf (hp.card (x.ge.trans x.le)) ?_
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) (M p)]

private lemma dressed_low (hp : Schedule p ι Y V c q)
    (hn : n ≤ c * M p) (hm : M p ≤ c * M p)
    {C A : Panel p ι Y V n ℂ} {σ : GQ} (x : View t w c σ C)
    {D E} (hD : Okay D) (hE : Okay E)
    (hA : MatSmall (10 * fee p) A) (hr : LowRank (quota p ι Y V) A) :
    ‖dress D C E + A‖ ≤ exp (cost p) ∧
    ∃ Z, Factors (exp (-200 * R L) * Fintype.card (Nodes p ι Y V (M p))) Z ∧
      ‖dress D C E + A - (dress D x.model E + Z)‖ ≤ noise p := by
  have hf := hp.fee_ge_one
  have hl := smallLast (Sheet ι V) hD.small
  have hk := smallLast (Sheet ι V) hE.small
  have hlog := log_card_le (by positivity) (hp.card' hn)
  have hlog' := log_card_le (by positivity) (hp.card' hm)
  constructor
  · have hs : MatSmall (10 * fee p) (dress D C E) :=
      ((hl.mul x.small).mul hk).mono (by linarith only [hf,hlog,hlog'])
    exact op_pay (hs.add hA) (hp.card' hn)
      (by rw [max_self]; linarith only [hf,hp.covers])
  · obtain ⟨Z,hZ,herr⟩ := (x.near.mul_left hl).mul_right hk
    refine ⟨Z+A, (factorsLow (hZ.add hr)).mono ?_, ?_⟩
    · apply le_trans _ (mul_le_mul_of_nonneg_right hp.rank (Nat.cast_nonneg _))
      exact le_of_eq (by unfold quota; ring)
    · rw [← add_assoc, add_sub_add_right_eq_sub, ← sub_sub]
      apply le_trans _ hp.error
      exact op_pay herr (hp.card' hn) (by linarith only [hf,hlog,hlog'])

private lemma rectify' (hp : Schedule p ι Y V c q)
    (hn : n ≤ c * M p) (hm : M p ≤ n)
    {C : Panel p ι Y V n qbar} (y : Patches C) (h1 : t.valid 1)
    (view : ∀ σ, t.valid σ → Nonempty (View t w c σ (C.map (emb σ)))) :
    Nonempty (Rect t w V c n) := by
  obtain ⟨x⟩ := view 1 h1
  have hf := hp.fee_ge_one
  obtain ⟨s,A,hprec,hpay,hr,hA⟩ := correctRank hf
    (by exact (neg_nonpos.mpr (by positivity)).trans (by positivity))
    (hp.card' (hm.trans hn)) y.limit x.small x.bound x.near
  refine ⟨hm, y.val s + A, ?_, ?_, x.model, x.mem, x.fault rfl, ?_, ?_⟩
  · exact ((y.paid s).add hpay).mono (by linarith only [hf,hp.covers])
  · intro σ hσ
    obtain ⟨x⟩ := view σ hσ
    obtain ⟨D,E,hD,hE,he⟩ := y.dressed s σ
    rw [Matrix.map_add _ (map_add _), he]
    exact (dressed_low hp hn (hm.trans hn) x hD hE (hA _) (hr.map _)).1
  · apply le_trans _ hp.error
    exact op_pay hprec (hp.card' hn) (by linarith only [hf])
  · intro σ hσ
    obtain ⟨x⟩ := view σ hσ
    obtain ⟨D,E,hD,hE,he⟩ := y.dressed s σ
    obtain ⟨Z,hZ,herr⟩ := (dressed_low hp hn (hm.trans hn) x hD hE (hA (emb σ)) (hr.map _)).2
    rw [Matrix.map_add _ (map_add _), he]
    exact ⟨x.model,x.mem,D,E,Z,hD,hE,hZ,herr⟩

theorem rectify [Gauge.ScalarCover.{0}] [NumberField t.K] {b : Y → ℕ}
    (r : Repeat t.grade b)
    (hp : Schedule p ι Y V c (loss t c)) (ht : t.delta = 0) (h1 : t.valid 1)
    (hh : Light t c h) (hh' : Light t c h')
    (x : Realization t h h' 10 c V (rate L) (M p)) :
    Nonempty (Rect t (repTest (aMask p Y) r) V c x.l) := by
  obtain ⟨a⟩ := patchable r hh' hp.toJetPlan (x.ge.trans x.le)
  obtain ⟨b'⟩ := patchable r hh hp.toJetPlan x.le
  have hF : Paid (fee p) x.F := by
    obtain ⟨d,hd,hF⟩ := den_of_height _ ((add_le_add_left x.height 1).trans hp.arc_cost)
    exact ⟨d,hd,fun u v => hF (u,v)⟩
  obtain ⟨y⟩ := patch_sandwich hF a b'
  exact rectify' hp x.le x.ge y h1 (view_sandwich hp (test_repTest r hp.clock) ht x)

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop
