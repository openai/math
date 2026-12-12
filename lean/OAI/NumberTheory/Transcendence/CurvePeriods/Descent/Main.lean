module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Link
public import OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Spec
public import OAI.NumberTheory.Transcendence.Tensor.Dual.Spec
import OAI.NumberTheory.Transcendence.CurvePeriods.Descent.Harness
import OAI.NumberTheory.Transcendence.CurvePeriods.Core.Growth

/-!
# Engine construction and key obstruction given bridges

We inventory the resources in the game (`Pool`). One scalar register
remains active, with funded passive resources (they provide the bundle
needed for a bridge at each future step). Some branches of earlier
bridges have been retired, with a large saving.

We use seed degeneration on an initial inventory, attaching the
catalyst to the passive resources. The target gathering cost now
serves as the benchmark throughout the descent. The initial penalty
against this benchmark is about 0.60 units; the budget additionally
allows for regular branch fees over the entire depth of the game.
A trim saving 0.85 units, or retirement saving one unit, more than
pays for all of that.

To build the engine we need only verify harness conditions: notably,
for the geometric accounting there is *no* deformation or
approximation to keep track of, just the low models.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Descent

open Pace MvPolynomial
open Shape hiding C
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp)

variable {L : ℕ} {p : Pace L}

open Filter Seed Bridge

/-! ## Budgets; currency unit R -/

def fee (L : ℕ) : ℝ := (L : ℝ)^10

def goal (L : ℕ) (O : Shape) (s : ℕ) : ℝ :=
  O.gather + 0.61 * R L + s * fee L

/-- Passive storage bound. -/
def store (p : Pace L) : ℝ := p.light + 2 * (depth L * p.light)

/-- Size allowance, in particular for the retired part. -/
def room (p : Pace L) (s : ℕ) : ℝ := 2 * store p + s

structure Ready (p : Pace L) : Prop where
  currency : 1000 ≤ (R L : ℝ)
  feePays : 100 ≤ fee L
  depthFee : depth L * fee L ≤ 0.01 * R L
  space (s) (hs : s ≤ depth L) : 4 * room p s + 1 ≤ cap p
  height : lam L ^ 4 * p.N ≤ Boost.height p - cap p
  precision : Boost.precision p + cap p ≤ (m L : ℝ)^20 * p.N

theorem ready : ∀ᶠ L in atTop, ∀ᶠ p in fast L, Ready p := by
  filter_upwards [eventually_ge_atTop 10, tendsto_lam.eventually (gt_mem_nhds zero_lt_one),
    tendsto_m.eventually (eventually_ge_atTop 2)] with L hL hlam hm
  have hc₁ : 0 < lam L ^ 3 - lam L ^ 4 :=
    sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ (lam_pos L) hlam (by decide))
  have hc₂ : 0 < (m L : ℝ)^20 - (m L : ℝ)^10 :=
    sub_pos.mpr (pow_lt_pow_right₀ (by exact_mod_cast hm) (by decide))
  have hc {t : ℝ} (ht : 0 < t) : ∀ᶠ p in fast L, cap p ≤ t * (p.N : ℝ) := by
    filter_upwards [((light_little L).const_mul_left ((L : ℝ)^20)).bound ht] with p hp
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at hp
    exact le_trans (le_abs_self _) hp
  filter_upwards [hc hc₁, hc hc₂] with p hb₁ hb₂
  have hL' : 10 ≤ (L : ℝ) := by exact_mod_cast hL
  have hd : 1 ≤ (depth L : ℝ) := by
    rw [depth, Nat.cast_pow]
    exact one_le_pow₀ (by linarith only [hL'])
  have hf : 100 ≤ fee L := by
    refine le_trans (by norm_num : (100:ℝ) ≤ 10^10) ?_
    unfold fee
    gcongr
  have hdf : depth L * fee L ≤ 0.01 * R L := by
    rw [R, depth, fee, Nat.cast_pow, Nat.cast_pow]
    have h2 : (10:ℝ)^2 ≤ (L : ℝ)^2 := by gcongr
    linear_combination 0.01 * (L:ℝ)^18 * h2
  have hr : 10000 * (depth L : ℝ) ≤ R L := by
    linear_combination 100 * hdf + 100 * (depth L : ℝ) * hf
  refine ⟨by linarith only [hd, hr], hf, hdf, ?_, ?_, ?_⟩
  · intro s hs
    have hl := light_one p
    rw [R, Nat.cast_pow] at hr
    unfold room store
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hr p.light_pos.le)
    have ha := le_mul_of_one_le_left p.light_pos.le hd
    have hb := le_mul_of_one_le_right (Nat.cast_nonneg (depth L)) hl
    linarith only [ha, hb, hl, Nat.cast_le (α := ℝ) |>.mpr hs]
  · unfold Boost.height
    linarith only [hb₁]
  · unfold Boost.precision
    linarith only [hb₂]

theorem store_lower (p : Pace L) : p.light ≤ store p := by
  have := p.light_pos
  exact le_add_of_nonneg_right (by positivity)

theorem room_lower (p : Pace L) (s) : store p + store p ≤ room p s := by
  rw [room, two_mul]
  exact le_add_of_nonneg_right (by positivity)

theorem goal_succ (O : Shape) (s : ℕ) : goal L O (s+1) = goal L O s + fee L := by
  simp [goal, add_mul, add_assoc]

/-! ## Funded passive resources -/

variable {n τ : Type} [Fintype n] [DecidableEq n] {Y : Type} [Fintype Y]
  {ch : Chart n τ} {s : ℕ} {I J O : Shape}

section
variable (p) (ch) (Y)

def Good (s : ℕ) (b : Bundle) : Prop :=
  b.Small p ∧ ∀ e : n ↪ Lane L, BridgeStep p s Y b e ch.views ch.high ch.low

/-- Can play through the remaining depth. -/
inductive Funded : ℕ → {I : Shape} → (I.Idx → ℂ) → ℝ → ℝ → Prop
  | done {I : Shape} {T : I.Idx → ℂ} {h c} (ht : Passive L T h c) :
      Funded (depth L) T h c
  | cons {s : ℕ} {I J : Shape} {T : I.Idx → ℂ} {F : J.Idx → ℂ}
      {h c h' c' : ℝ} {b : Bundle}
      (ht : Passive L T h c)
      (hb : Good p Y ch s b)
      (hr : Res (tmul (b.tensor p Y) F) T)
      (hh : p.light + h' ≤ h)
      (hc : (b.shape p Y).gather + c' ≤ c)
      (tail : Funded (s+1) F h' c') :
      Funded s T h c

end

namespace Funded

variable {T : I.Idx → ℂ} {h c : ℝ}

theorem passive (hf : Funded p Y ch s T h c) : Passive L T h c := by
  cases hf <;> assumption

/-- Tensor in any passive resource. -/
theorem prod (hf : Funded p Y ch s T h c) {U : J.Idx → ℂ} {h' c' : ℝ}
    (hu : Passive L U h' c') :
    Funded p Y ch s (tmul T U) (h + h') (c + c') := by
  induction hf with
  | done ht => exact done (ht.prod hu)
  | cons ht hb hr hh hc _ ih =>
    exact cons (ht.prod hu) hb ((res_assoc' _ _ _).trans (hr.prod (res_refl _)))
      (by rw [← add_assoc]; exact add_le_add hh le_rfl)
      (by rw [← add_assoc]; exact add_le_add hc le_rfl) ih

theorem preload (w : Works p Y) (hg : ∀ s < depth L, ∃ b, Good p Y ch s b)
    (hs : s ≤ depth L) :
    ∃ (I : Shape) (T : I.Idx → ℂ),
      Funded p Y ch s T (((depth L : ℝ) - s) * p.light) I.gather ∧
      Starts L T (((depth L : ℝ) - s) * p.light) (((depth L : ℝ) - s) * fee L) := by
  induction hs using Nat.decreasingInduction with
  | self =>
    simp only [sub_self, zero_mul]
    exact ⟨unitFmt, one, by rw [gather_unit]; exact done (Passive.unit L), Starts.unit L⟩
  | of_succ s hs ih =>
    obtain ⟨I, F, hf, hi⟩ := ih
    obtain ⟨b, hb⟩ := hg s hs
    have pass := (w.bundle b hb.1).prod hf.passive
    have start : Starts L (b.tensor p Y) p.light (fee L) := w.bundleStart b hb.1
    have step (a : ℝ) :
        ((depth L : ℝ) - s) * a = a + ((depth L : ℝ) - (s+1 : ℕ)) * a := by
      push_cast
      ring
    refine ⟨_, tmul (b.tensor p Y) F, ?_, ?_⟩
    · rw [gather_prod start.nonempty hi.nonempty, step]
      exact cons pass hb (res_refl _) le_rfl le_rfl hf
    · rw [step p.light, step (fee L)]
      exact start.prod hi

end Funded

/-! ## Inventory -/

def Pool (p : Pace L) (Y : Type) [Fintype Y] (ch : Chart n τ)
    (s : ℕ) (T : O.Idx → Pol L) : Prop :=
  ∃ (I : Shape) (t : I.Idx → ℂ) (h c : ℝ),
    Funded p Y ch s t h c ∧ h ≤ store p ∧
    (scalarShape p 0).gather + c ≤ goal L O s ∧
    ∃ R₀ reg,
      Cash R₀ (room p s) (goal L O s - R L) ∧
      Res (tmul (scalar p s) (C ∘ t)) reg ∧ T = R₀ + reg

namespace Pool

def first (p : Pace L) (Y : Type) [Fintype Y] (ch : Chart n τ)
    (O : Shape) : Set (O.Idx → ℂ) :=
  {y | ∃ T, Pool p Y ch 0 T ∧ (∀ z, Limited p (T z)) ∧ ∃ x, eval x ∘ T = y}

variable (r : Ready p) (w : Works p Y)

include w in
theorem first_mem {t : I.Idx → ℂ} {h c : ℝ} (hf : Funded p Y ch 0 t h c)
    (hh : h ≤ store p) (hc : (scalarShape p 0).gather + c ≤ goal L O 0)
    {x} {v : O.Idx → ℂ} (hv : Res (tmul (eval x ∘ scalar p 0) t) v) :
    v ∈ first p Y ch O := by
  obtain ⟨q, rfl⟩ := hv
  let T := act (C ∘ q) (tmul (scalar p 0) (C ∘ t))
  have lim i : Limited p (scalar p 0 i) := fun d hd =>
    neg_le_neg ((w.controlled 0 (Nat.zero_le _)).mass i d hd)
  refine ⟨T, ⟨_, t, _, _, hf, hh, hc, 0, T, Cash.zero, ⟨_,rfl⟩, (zero_add _).symm⟩,
    fun z => ?_, x, funext fun z => ?_⟩
  · refine High.sum fun i _ => ?_
    rw [← map_kernel]
    exact ((lim _).mul_C _).mul_C _
  · refine (map_act ..).trans ?_
    rw [map_tmul]
    simp [Function.comp_def]

include r w in
theorem launch (hg : ∀ s < depth L, ∃ b, Good p Y ch s b) :
    ∃ (O : Shape), Fits O (cap p) ∧
      ∃ v : O.Idx → ℂ, Full L v ∧ v ∈ closure (first p Y ch O) := by
  obtain ⟨I,t,hf,hi⟩ := Funded.preload w hg (Nat.zero_le _)
  rw [Nat.cast_zero, sub_zero] at hf hi
  obtain ⟨x,hx⟩ := w.scalarStart
  obtain ⟨K,cat,c,hcat,O,v,hfit,hfull,hcost,hdeg⟩ := hx.prod hi
  refine ⟨O, Fits.mono hfit ?_, v, hfull, ?_⟩
  · have hb := r.space 0 (Nat.zero_le _)
    simp only [room, store, Nat.cast_zero] at hb
    linarith only [hb, p.light_pos, mul_nonneg (Nat.cast_nonneg (depth L)) p.light_pos.le]
  · refine closure_mono ?_ hdeg
    intro y hy
    refine first_mem w (hf.prod hcat) ?_ ?_ (x := x) ((res_assoc' _ _ _).trans hy)
    · exact le_of_eq (by unfold store; ring)
    · rw [gather_prod hx.nonempty hi.nonempty] at hcost
      rw [goal, Nat.cast_zero, zero_mul]
      linarith only [hcost, r.depthFee]

section

/-! ### Step with earmarked bundle -/

variable {F : J.Idx → ℂ} {h c : ℝ} {b : Bundle}
    (hf : Funded p Y ch (s+1) F h c)
    (hh : p.light + h ≤ store p)
    (hc : (scalarShape p 0).gather + ((b.shape p Y).gather + c) ≤ goal L O s)

include r hf hh hc

/-- Cash in the thin output, adding the regular output to the
ongoing resources. -/
theorem post {e : n ↪ Lane L} {v Z}
    (hm : LowModel p s Y b e (ch.low v) Z)
    {T U : O.Idx → Pol L}
    (ht : Cash T (room p s) (goal L O s - R L))
    (hu : Res (tmul (wind e (ch.low v)⁻¹ ∘ Z) (C ∘ F)) U) :
    Pool p Y ch (s+1) (T + U) := by
  obtain ⟨reg, thin, rfl, ⟨_, f, pf, reg_res⟩, ⟨_, g, pg, thin_res⟩⟩ := hm
  obtain ⟨q, rfl⟩ := hu
  let W := (wind e (ch.low v)⁻¹).toRingHom
  let send z := act q (tmul (W ∘ z) (C ∘ F))
  change Pool _ _ _ _ (T + send (reg + thin))
  rw [show send (reg + thin) = send thin + send reg by
    rw [add_comm (send _)]
    funext
    simp only [send, act, tmul, Function.comp_apply, Pi.add_apply, map_add, add_mul,
      Finset.sum_add_distrib], ← add_assoc]
  have WC {A : Type} (u : A → ℂ) : W ∘ (C ∘ u) = C ∘ u :=
    funext fun _ => pump_C ..
  have hsend z : Res (tmul (W ∘ z) (C ∘ F)) (send z) := ⟨q, rfl⟩
  -- Thin existential output
  have rt : Res (C ∘ tmul g F) (send thin) := by
    have ht := thin_res.map W
    rw [WC] at ht
    rw [map_tmul]
    exact (ht.prod (res_refl _)).trans (hsend _)
  have cash := Cash.of_passive (pg.prod hf.passive) rt
  -- Assemble
  refine ⟨_, _, _, _, hf.prod pf, by rwa [add_comm], ?_, _, _, ht.add cash ?_ ?_ ?_, ?_, rfl⟩
  · rw [goal_succ, fee, regularCost]
    linarith only [hc]
  · simp [room, add_assoc]
  · unfold room
    push_cast
    linarith only [hh, Nat.cast_nonneg (α := ℝ) s]
  · rw [goal_succ, ← le_sub_iff_add_le, thinCost, scalarShape_gather]
    exact max_le (by linarith only [r.feePays]) (by linarith only [r.feePays, hc])
  · have hr := reg_res.map W
    rw [map_tmul, WC, show W ∘ (pump e (fun _ => ch.low v) ∘ scalar p (s+1)) =
      scalar p (s+1) from funext fun _ => unwind e (ch.unit v) _] at hr
    rw [map_tmul]
    exact (((res_refl _).prod (res_comm _ _)).trans (res_assoc' _ _ _)).trans
      ((hr.prod (res_refl _)).trans (hsend _))

include w in
theorem harness (hs : s < depth L) (b_ok : Good p Y ch s b) :
    Harness p ch (Pool (O := O) p Y ch (s+1)) (stock p s Y b) F (room p s)
      (goal L O s - R L) c
      ((scalarShape p s).gather - 0.85 * R L + (b.shape p Y).gather) := by
  have pb := w.bundle b b_ok.1
  have hl := store_lower p
  have hs' := room_lower p s
  have := p.light_pos
  have hroom : p.light + p.light ≤ room p s := (add_le_add hl hl).trans hs'
  have tiny {t : (scalarShape p s).Idx → Pol L} (ht : Controlled p t) z :
      Tiny (tmul t (C ∘ b.tensor p Y) z) (room p s) := by
    have hb i : Tiny (t i) p.light :=
      ⟨ht.norm i, show t i ∈ coeffsSubring _ ⊥ by rw [coeffsSubring_bot]; exact ht.integer i⟩
    exact ((hb _).mul (tiny_passive pb _).const).mono hroom
  refine {
    hpos := (by positivity : 0 ≤ p.light + p.light).trans hroom
    room := r.space _ hs.le
    cost := ?_
    buffer := sub_nonneg.mp ((show 0 ≤ lam L ^ 4 * p.N by positivity).trans r.height)
    passive := hf.passive.mono (by linarith only [p.light_pos, hl, hs', hh]) le_rfl
    size := ((Fits.prod (w.card s hs.le)) pb.fits).mono hroom
    tiny := tiny (w.controlled s hs.le)
    cut := ?_
    rule := ?_
  }
  · have hc' : s * fee L ≤ 0.01 * R L :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs.le)
        (by unfold fee; positivity)).trans r.depthFee
    rw [scalarShape_gather, ← le_sub_iff_add_le]
    unfold goal at hc ⊢
    apply max_le <;> linarith only [hc', hc, r.currency]
  · intro t ht
    obtain ⟨trim, htrim, hd, hp⟩ := w.finish _ hs.le t ht
    refine ⟨_, tiny htrim, fun i => ?_, fun x => ?_⟩
    · rw [stock, tmul, tmul, ← sub_mul]
      apply High.mul_C
      exact hd _
    · rw [map_tmul, show eval x ∘ (C ∘ b.tensor p Y) = b.tensor p Y from funext fun _ => eval_C _]
      exact (hp x).prod pb.price
  · intro e
    exact ⟨_, Boost.Deform.weaken (b_ok.2 e) r.height r.precision,
      fun _ _ hm _ ht _ hu => post r hf hh hc hm ht hu⟩

end

include r w in
theorem runs (hg : ∀ s < depth L, ∃ b, Good p Y ch s b) :
    Runs p ch := by
  obtain ⟨O,hfit,hlaunch⟩ := launch r w hg
  refine ⟨O, Pool p Y ch, hfit, hlaunch, ?_⟩
  rintro s hs _ ⟨_, t, h, c, hf, hh, hc, T, U, ht, hu, rfl⟩
  cases hf with
  | done => exact (lt_irrefl _ hs).elim
  | cons _ b_ok hr hh' hc' hf =>
    apply (harness r w hf (hh'.trans hh) ((add_le_add le_rfl hc').trans hc) hs b_ok).makes ht
    have hpre := hr.map (C (σ := Vars L))
    rw [map_tmul] at hpre
    exact (res_assoc _ _ _).trans (((res_refl _).prod hpre).trans hu)

end Pool

theorem runs [Seed.Results]
    (hb : AdmitsBridge Y ch.views ch.high ch.low) :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, Runs p ch := by
  filter_upwards [hb, ready, Seed.Results.works Y] with L hb hr hw
  filter_upwards [hb, hr, hw] with p hb hr hw
  exact Pool.runs hr hw hb

end OAI.NumberTheory.Transcendence.CurvePeriods.Descent

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Descent

public theorem KeyFromBridge.assemblyStep [Tensor.Dual.Multiplicity]
    [Boost.Results] [Seed.Results] : KeyFromBridge := by
  intro K _ _ n _ _ i cmp S D H L hH hL Y _ hb
  exact obstruction D hH hL (runs hb)

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
