module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Calibration
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticTest.Pair

/-!
# Pass by tests

Part of the EllipticTest argument.

We axiomatize the following situation. Some states are privileged (base states).
In our application these satisfy a vertical return condition and a finiteness condition.
All we care about here is that they are closed under product, include the hot point,
and are preserved by equivalences of strands.

A probe is a nonnegative measurement on arena states which is Lipschitz,
quasiconvex, W-quasiconvex, and invariant under alphabet permutations commuting
with our designated vertical group. For tests which measure macroscopic states, we just
use probes at each scale. Now `Pass x ε` says that every test bounded above by b on
base states is bounded above by b+ε at x.

Pass has various stability properties, such as under horizontal action (scripts
with commuting gates). Perhaps less obvious, Pass survives **products**: given a
test on a product, we can "plug in" one of the inputs to see it as a test on
the other strand, and similarly for the other input. Sandwiching them gives the result.

The final calibration predicate needs to do one more relaxation: Pass with arbitrarily
small tolerance at the expense of allowing padding with an auxiliary strand.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Circuit Return CAT
open scoped Alphabet unitInterval

namespace EllipticReturn.Probe

variable {A : StateSpace} {X Y G : Type} [Group G]
variable {ρ : G →* Equiv.Perm X} {Δ : A X → ℝ}

lemma continuous (h : Probe ρ Δ) : Continuous Δ :=
  have ht : LipschitzWith 10 Δ := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [Real.dist_eq, NNReal.coe_ofNat] using h.lip x y
  ht.continuous

lemma bigger {H : Type} [Group H] (τ : H →* Equiv.Perm X) (j : G →* H)
    (h : Probe (τ.comp j) Δ) : Probe τ Δ :=
  {h with invariant := fun e he => h.invariant e (fun g => he (j g))}

lemma precomp (h : Probe ρ Δ) {τ : G →* Equiv.Perm Y} {f : A Y → A X}
    (hf : Isometry f) (hw : WMap f)
    (he : ∀ e : Equiv.Perm Y, (∀ g, Commute e (τ g)) →
      ∃ e' : Equiv.Perm X, (∀ g, Commute e' (ρ g)) ∧ ∀ x, f (run e x) = run e' (f x)) :
    Probe τ (fun x => Δ (f x)) where
  nonneg _ := h.nonneg _
  lip x y := (h.lip (f x) (f y)).trans_eq (by rw [hf.dist_eq])
  chord_le x y t := by
    rw [hf.map_chord]
    exact h.chord_le ..
  w_le u b hu := by
    let v : C(Circle, A X) := ⟨_, hw.continuous.comp u.continuous⟩
    rw [hw.map u v (fun _ => rfl)]
    exact h.w_le v b hu
  invariant e he' x := by
    obtain ⟨e', hcomm, hx⟩ := he e he'
    rw [hx, h.invariant _ hcomm]

lemma relabel (h : Probe ρ Δ) {τ : G →* Equiv.Perm Y}
    (e : Y ≃ X) (he : ∀ g a, e (τ g a) = ρ g (e a)) :
    Probe τ (fun x => Δ (run e x)) := by
  refine h.precomp (isometry_run (show Y ⇝ X from e)) (PreservesInterpolation.wMap_run (show Y ⇝ X from e))
    (fun p hp => ?_)
  refine ⟨e.symm.trans (p.trans e), fun g => ?_, fun x => ?_⟩
  · apply Equiv.ext
    intro a
    obtain ⟨b, rfl⟩ := e.surjective a
    change e (p (e.symm (ρ g (e b)))) = ρ g (e (p (e.symm (e b))))
    rw [← he, ← he, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact congrArg e (DFunLike.congr_fun (hp g).eq b)
  · change run e (run p x) = run (invG e ⨟ p ⨟ e) (run e x)
    rw [run_seq, run_inv, run_seq]

end EllipticReturn.Probe

namespace EllipticTest

open EllipticReturn Strand Filter

variable {ι : Type} {B : ScaledFamily ι} {S T : Strand B}

/-- A test for macroscopic states. -/
structure Trial (S : Strand B) where
  Δ : ∀ i, B.arena i (S.X i) → ℝ
  ok : ∀ᶠ i in B.U, Probe (S.rot i) (Δ i)

namespace Trial

/-- Numerical value of the test -/
def val (d : Trial S) (x : S.At) : RealGerm B.U :=
  B.root.eval fun i => d.Δ i (x i)

lemma val_nonneg (d : Trial S) (x : S.At) : 0 ≤ d.val x :=
  B.root.eval_nonneg (d.ok.mono fun _ h => h.nonneg _)

lemma val_sub (d : Trial S) (x y : S.At) :
    |d.val x - d.val y| ≤ 10 * x.distRoot y := by
  rw [val, val, ← Scale.eval_sub, ← Scale.eval_abs, StateFamily.distRoot,
    ← map_ofNat (algebraMap ℝ (RealGerm B.U)) 10, ← B.root.eval_const_mul]
  exact B.root.eval_mono (d.ok.mono fun _ h => h.lip ..)

lemma val_weft (d : Trial S) (x y : S.At) (t : I) :
    d.val (weft x y t) ≤ max (d.val x) (d.val y) := by
  rw [val, val, val, ← Scale.eval_max]
  exact B.root.eval_mono (d.ok.mono fun _ h => h.chord_le ..)

lemma val_pull (d : Trial S) {Γ : Type} (e : Tow S Γ) (p : RotationTree ι Γ) (x : S.At) :
    d.val (e.pull p x) ≤ d.val x := by
  refine B.root.eval_mono (d.ok.mono fun i h => ?_)
  refine p.run_prop (P := fun y => d.Δ i y ≤ d.Δ i (x i)) ?_ ?_ ?_ i le_rfl
  · intro a y hy
    rwa [h.invariant _ (e.comm i a)]
  · intro t y z hy hz
    exact (h.chord_le y z t).trans (max_le hy hz)
  · intro u hu
    exact h.w_le u _ hu

/-- Pull a trial back along a relabeling -/
abbrev back (d : Trial T) (e : Zip S T) : Trial S where
  Δ i x := d.Δ i (run (e.perm i) x)
  ok := d.ok.mono fun i h => h.relabel (e.perm i) (e.rotates i)

lemma val_back (d : Trial T) (e : Zip S T) (x : S.At) :
    (d.back e).val x = d.val (e.send x) := rfl

/-- Plug in an input on the left -/
abbrev plugLeft (d : Trial (S.prod T)) (x : S.At) : Trial T where
  Δ i y := d.Δ i (x i ⊠ y)
  ok := d.ok.mono fun i h => by
    refine h.precomp (isometry_pack_left (x i)) ⟨(isometry_pack_left (x i)).continuous, ?_⟩ ?_
    · intro u v hu
      simpa only [wCenter_const] using
        PreservesInterpolation.wMap_pack.map (ContinuousMap.const _ (x i)) u v hu
    · intro e he
      refine ⟨Equiv.prodCongr (Equiv.refl _) e, ?_, ?_⟩
      · exact fun g => Equiv.ext fun a => Prod.ext rfl (DFunLike.congr_fun (he g).eq a.2)
      · intro y
        refine Eq.trans ?_ (run_par idG e (x i) y).symm
        rw [run_id]

lemma val_plugLeft (d : Trial (S.prod T)) (x : S.At) (y : T.At) :
    (d.plugLeft x).val y = d.val (mate x y) := rfl

end Trial

/-- Base states -/
abbrev BaseFam (B : ScaledFamily ι) := ∀ ⦃S : Strand B⦄, S.At → Prop

structure Grounded (P : BaseFam B) : Prop where
  hot (S : Strand B) : P (Strand.hot S)
  zip {S T : Strand B} (e : Zip S T) {x : S.At} : P x → P (e.send x)
  mate {S T : Strand B} {x : S.At} {y : T.At} : P x → P y → P (mate x y)

def Pass (P : BaseFam B) (x : S.At) (ε : ℝ) : Prop :=
  ∀ (d : Trial S) (b : RealGerm B.U), (∀ y, P y → d.val y ≤ b) →
    d.val x ≤ b + algebraMap ℝ _ ε

namespace Pass

variable {P : BaseFam B} {x x' : S.At} {y : T.At} {ε ε' : ℝ}

lemma mono (hx : Pass P x ε) (h : ε ≤ ε') : Pass P x ε' :=
  fun d b hb => (hx d b hb).trans (add_le_add le_rfl ((algebraMap_strictMono _).monotone h))

lemma base (hx : P x) : Pass P x 0 :=
  fun _ _ hb => by rw [map_zero, add_zero]; exact hb x hx

lemma weft (hx : Pass P x ε) (hx' : Pass P x' ε) (t : I) :
    Pass P (Strand.weft x x' t) ε :=
  fun d b hb => (d.val_weft x x' t).trans (max_le (hx d b hb) (hx' d b hb))

lemma tow (hx : Pass P x ε) {Γ : Type} (e : Tow S Γ) (p : RotationTree ι Γ) :
    Pass P (e.pull p x) ε :=
  fun d b hb => (d.val_pull e p x).trans (hx d b hb)

lemma close (hx : Pass P x ε) {r : ℝ} (hd : x.distRoot x' ≤ algebraMap ℝ _ r) :
    Pass P x' (ε + 10 * r) := by
  rw [StateFamily.distRoot_comm] at hd
  intro d b hb
  rw [map_add, ← add_assoc, map_mul, map_ofNat]
  exact ((sub_le_iff_le_add').mp (abs_le.mp (d.val_sub x' x)).2).trans
    (add_le_add (hx d b hb) (mul_le_mul_of_nonneg_left hd (by norm_num)))

lemma alike (hx : Pass P x ε) (h : Grounded P) (e : Alike x y) :
    Pass P y ε := by
  obtain ⟨f, rfl⟩ := e
  exact fun d b hb => hx (d.back f) b (fun _ hz => hb _ (h.zip f hz))

lemma base_mate (hx : P x) (hy : Pass P y ε) (h : Grounded P) :
    Pass P (mate x y) ε :=
  fun d b hb => hy (d.plugLeft x) b (fun _ hz => hb _ (h.mate hx hz))

lemma mate_base (hx : Pass P x ε) (hy : P y) (h : Grounded P) :
    Pass P (mate x y) ε :=
  (base_mate hy hx h).alike h (.swap ..)

/-- Product of passes -/
lemma prod (hx : Pass P x ε) (hy : Pass P y ε') (h : Grounded P) :
    Pass P (mate x y) (ε + ε') := by
  intro d b hb
  rw [map_add, ← add_assoc]
  exact hy (d.plugLeft x) _ (fun _ hz => hx.mate_base hz h d b hb)

end Pass

/-!
## Stabilization

We relax by allowing padding with the hot state on an auxiliary strand.
This enables a cancellation principle by dilution; see below.
-/

def Padded (P : BaseFam B) (x : S.At) (ε : ℝ) : Prop :=
  ∃ T : Strand B, Pass P (mate x T.hot) ε

def Steady (P : BaseFam B) (x : S.At) : Prop :=
  ∀ ε > 0, Padded P x ε

variable {P : BaseFam B} {x x' : S.At} {y : T.At} {ε ε' : ℝ}

lemma Padded.cancel_hot (hx : Padded P (mate x T.hot) ε) (h : Grounded P) : Padded P x ε := by
  obtain ⟨U, hU⟩ := hx
  refine ⟨T.prod U, ?_⟩
  rw [hot_prod]
  exact hU.alike h (.assoc ..)

lemma Padded.close (hx : Padded P x ε) {r : ℝ} (hd : x.distRoot x' ≤ algebraMap ℝ _ r) :
    Padded P x' (ε + 10 * r) := by
  obtain ⟨U, hU⟩ := hx
  exact ⟨U, hU.close (by rwa [d_mate_right])⟩

lemma Pass.steady (hx : Pass P x 0) (h : Grounded P) : Steady P x :=
  fun _ he => ⟨S, (hx.mate_base (h.hot S) h).mono he.le⟩

namespace Steady

lemma base (hx : P x) (h : Grounded P) : Steady P x :=
  (Pass.base hx).steady h

lemma hot (h : Grounded P) (S : Strand B) : Steady P S.hot :=
  base (h.hot S) h

lemma of_approx (hx : ∀ r > (0:ℝ), ∃ z : S.At, Steady P z ∧ z.distRoot x ≤ algebraMap ℝ _ r) :
    Steady P x := by
  intro ε he
  obtain ⟨z, hz, hd⟩ := hx (ε / 20) (by positivity)
  rw [show ε = ε / 2 + 10 * (ε / 20) by ring]
  exact (hz _ (half_pos he)).close hd

lemma of_approx_sq
    (hx : ∀ r > (0:ℝ), ∃ z : S.At, Steady P z ∧ z.sq x ≤ algebraMap ℝ _ r) :
    Steady P x := by
  refine of_approx (fun r hr => ?_)
  obtain ⟨z, hz, hd⟩ := hx (r^2) (by positivity)
  exact ⟨z, hz, (z.distRoot_le_iff _ hr.le).mpr hd⟩

lemma congr (hx : Steady P x) (hd : x.sq x' = 0) : Steady P x' :=
  of_approx_sq fun _ hr => ⟨x, hx, by
    rw [hd, ← map_zero (algebraMap ℝ (RealGerm B.U))]
    exact (algebraMap_strictMono _).monotone hr.le⟩

lemma prod (hx : Steady P x) (hy : Steady P y) (h : Grounded P) :
    Steady P (mate x y) := by
  intro ε he
  obtain ⟨U, hU⟩ := hx _ (half_pos he)
  obtain ⟨V, hV⟩ := hy _ (half_pos he)
  refine ⟨U.prod V, ?_⟩
  rw [hot_prod, ← add_halves ε]
  exact (hU.prod hV h).alike h (.shuffle ..)

lemma chord (hx : Steady P x) (hx' : Steady P x') (h : Grounded P) (t : I) :
    Steady P (weft x x' t) := by
  intro ε he
  obtain ⟨U, hU⟩ := hx ε he
  obtain ⟨V, hV⟩ := hx' ε he
  refine ⟨U.prod V, ?_⟩
  rw [← weft_self (U.prod V).hot t, ← weft_mate, hot_prod]
  apply Pass.weft
  · exact (hU.mate_base (h.hot V) h).alike h (.assoc ..)
  · exact (hV.mate_base (h.hot U) h).alike h
      (.trans (.assoc ..) (.prod (.refl _) (.swap ..)))

lemma alike (hx : Steady P x) (h : Grounded P) (e : Alike x y) : Steady P y := by
  intro ε he
  obtain ⟨U, hU⟩ := hx ε he
  exact ⟨U, hU.alike h (e.prod (.refl _))⟩

lemma tow (hx : Steady P x) {Γ : Type} (e : Tow S Γ) (p : RotationTree ι Γ) :
    Steady P (e.pull p x) := by
  intro ε he
  obtain ⟨U, hU⟩ := hx ε he
  exact ⟨U, by rw [← e.pad_pull_hot]; exact hU.tow _ _⟩

/-! ## Dilution and cancellation -/

/-- Dilute a spectator: average with itself in a separate register. -/
private lemma dilute (hx : Steady P (mate x y)) (h : Grounded P) :
    ∃ U : Strand B, ∃ z : U.At, Steady P (mate x z) ∧ z.sq U.hot = y.sq T.hot / 2 := by
  have h₁ := (hx.prod (hot h T) h).alike h (.assoc ..)
  have h₂ := h₁.alike h (.prod (.refl _) (.swap ..))
  have h₃ := h₁.chord h₂ h halfTime
  rw [weft_mate, weft_self, weft_mate] at h₃
  refine ⟨T.prod T, _, h₃, ?_⟩
  rw [hot_prod, sq_mate]
  rw [StateFamily.sq, StateFamily.sq, StateFamily.sq, ← Scale.eval_add,
    ← map_ofNat (algebraMap ℝ (RealGerm B.U)) 2, ← B.eval_div_const]
  refine B.eval_congr (.of_forall fun i => ?_)
  simp only [weft, StateFamily.geo, dist_chord_left, dist_chord_right, coe_halfTime]
  rw [dist_comm (T.hot i) (y i)]
  ring

open scoped Topology in
private lemma dilute_arbitrarily (hx : Steady P (mate x y)) (h : Grounded P)
    {C : ℝ} (hd : y.sq T.hot ≤ algebraMap ℝ _ C) (r : ℝ) (hr : 0 < r) :
    ∃ U : Strand B, ∃ z : U.At, Steady P (mate x z) ∧ z.sq U.hot ≤ algebraMap ℝ _ r := by
  have hN (n : ℕ) : ∃ U : Strand B, ∃ z : U.At, Steady P (mate x z) ∧
      z.sq U.hot ≤ algebraMap ℝ _ (C / 2^n) := by
    induction n with
    | zero => rw [pow_zero, div_one]; exact ⟨_, _, hx, hd⟩
    | succ n ih =>
      obtain ⟨U, z, hz, hc⟩ := ih
      obtain ⟨V, t, ht, he⟩ := dilute hz h
      refine ⟨V, t, ht, ?_⟩
      rw [he, pow_succ, ← div_div, map_div₀, map_ofNat]
      gcongr
  have ht : Tendsto (fun n : ℕ => C / 2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hr)).exists
  obtain ⟨U, z, hz, hc⟩ := hN n
  exact ⟨U, z, hz, hc.trans ((algebraMap_strictMono _) hn).le⟩

lemma fst (hx : Steady P (mate x y)) (h : Grounded P)
    {C : ℝ} (hd : y.sq T.hot ≤ algebraMap ℝ _ C) :
    Steady P x := by
  intro ε he
  obtain ⟨U, z, hz, hc⟩ := dilute_arbitrarily hx h hd ((ε / 20)^2) (by positivity)
  rw [show ε = ε / 2 + 10 * (ε / 20) by ring]
  refine ((hz _ (half_pos he)).close (x' := mate x U.hot) ?_).cancel_hot h
  rw [d_mate_left]
  exact (z.distRoot_le_iff _ (by positivity)).mpr hc

lemma snd (hx : Steady P (mate x y)) (h : Grounded P)
    {C : ℝ} (hd : x.sq S.hot ≤ algebraMap ℝ _ C) :
    Steady P y :=
  (hx.alike h (.swap ..)).fst h hd

end Steady

end EllipticTest

end OAI.NumberTheory.Transcendence.Schanuel
