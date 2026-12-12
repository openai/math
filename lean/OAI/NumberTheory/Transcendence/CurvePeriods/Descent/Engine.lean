module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Boost.Spec
public import OAI.NumberTheory.Transcendence.CurvePeriods.Descent.Signal
public import OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Price
public import OAI.NumberTheory.Transcendence.Tensor.Dual.Spec
import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerEval
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Sum
import OAI.NumberTheory.Transcendence.CurvePeriods.Core.Growth

/-!
# Descent engine

Assuming the input of the key obstruction and an abstract descent
engine (motivated by §i11–12), we use the arithmetic multiplicity
obstruction to select a probe and the boost to touch off a contradictory
walk.

We also include lemmas for tracking size and integrality of polynomial
constructions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Descent

open Pace MvPolynomial Tensor.Dual
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp)

variable {L : ℕ} {p : Pace L} {P : Type}

/-! ## Tiny objects -/

/-- A distinguished subring of integers. -/
class Whole (R : Type) [CommRing R] where
  whole : Subring R
export Whole (whole)

abbrev integers (R : Type) [CommRing R] [Whole R] : Subring R := whole

instance : Whole ℂ := ⟨⊥⟩

instance {R : Type} [CommRing R] [Whole R] : Whole (MvPolynomial P R) :=
  ⟨coeffsSubring _ whole⟩

structure Tiny {R : Type} [SeminormedCommRing R] [Whole R]
    (x : R) (a : ℝ) : Prop where
  norm : ‖x‖ ≤ exp a
  int : x ∈ integers R

namespace Tiny

variable {R : Type} [SeminormedCommRing R] [Whole R]
  {x y : R} {a b c : ℝ} {Q : Type}

theorem mono (hx : Tiny x a) (h : a ≤ b) : Tiny x b :=
  ⟨hx.norm.trans (Real.exp_le_exp.mpr h), hx.int⟩

theorem zero : Tiny (0 : R) a :=
  ⟨by simpa using (Real.exp_pos a).le, zero_mem _⟩

theorem add (hx : Tiny x a) (hy : Tiny y b)
    (ha : a + 1 ≤ c) (hb : b + 1 ≤ c) : Tiny (x + y) c := by
  refine ⟨(norm_add_le ..).trans ?_, add_mem hx.int hy.int⟩
  have bound {d} (h : d + 1 ≤ c) : exp d * 2 ≤ exp c := by
    refine le_trans ?_ (Real.exp_le_exp.mpr h)
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1)
      (Real.exp_pos _).le
  linarith only [bound ha, bound hb, hx.norm, hy.norm]

theorem mul (hx : Tiny x a) (hy : Tiny y b) : Tiny (x * y) (a + b) := by
  refine ⟨(norm_mul_le ..).trans ?_, mul_mem hx.int hy.int⟩
  rw [Real.exp_add]
  exact mul_le_mul hx.norm hy.norm (norm_nonneg _) (Real.exp_pos _).le

theorem mul_free (hx : Tiny x 0) (hy : Tiny y b) : Tiny (x * y) b :=
  (hx.mul hy).mono (by simp)

theorem sum {I : Type} [Fintype I] {f : I → R}
    (hi : (Fintype.card I : ℝ) ≤ exp a) (h : ∀ i, Tiny (f i) b) :
    Tiny (∑ i, f i) (a + b) := by
  refine ⟨(norm_sum_le_of_le _ (fun i _ => (h i).norm)).trans ?_,
    sum_mem fun i _ => (h i).int⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.exp_add]
  exact mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le

theorem var [NormOneClass R] (i : P) : Tiny (X i : MvPolynomial P R) 0 :=
  ⟨by rw [norm_X, Real.exp_zero], X_mem_coeffsSubring _⟩

theorem const (hx : Tiny x a) : Tiny (C x : MvPolynomial P R) a :=
  ⟨by rw [norm_C]; exact hx.norm, C_mem_coeffsSubring.mpr hx.int⟩

variable {f : MvPolynomial P R}

theorem relabel (hf : Tiny f a) (i : P → Q) : Tiny (rename i f) a := by
  refine ⟨(norm_rename_le ..).trans hf.norm, ?_⟩
  rw [show rename i = bind₁ (X (R := R) ∘ i) by ext; simp]
  exact bind₁_mem_coeffsSubring (x := X ∘ i) hf.int (fun _ => X_mem_coeffsSubring _)

theorem map_C (hf : Tiny f a) :
    Tiny (map C f : MvPolynomial P (MvPolynomial Q R)) a :=
  ⟨by rw [MvPolynomial.norm_map norm_C]; exact hf.norm,
    map_mem_coeffsSubring hf.int (fun _ => C_mem_coeffsSubring.mpr)⟩

theorem flat {f : MvPolynomial P (MvPolynomial Q R)} (hf : Tiny f a) :
    Tiny ((sumAlgEquiv R P Q).symm f) a :=
  ⟨by rw [norm_sumAlgEquiv_symm]; exact hf.norm,
    (sumAlgEquiv_symm_mem_coeffsSubring ..).mpr hf.int⟩

/-- Evaluate at roots of unity: an algebraic integer; its conjugates
are the evaluations at the conjugate roots. -/
theorem roots {g : MvPolynomial P ℂ} (hg : Tiny g a)
    {q : P → qbar} (hq : ∀ i, IsOfFinOrder (q i)) :
    ∃ z : qbar, IsIntegral ℤ z ∧
      (∀ σ : qbar →+* ℂ, σ z = eval (σ ∘ q) g) ∧
      (∀ σ : qbar →+* ℂ, ‖σ z‖ ≤ exp a) := by
  have hi : g ∈ coeffsSubring _ ⊥ := hg.int
  rw [coeffsSubring_bot] at hi
  obtain ⟨f, rfl⟩ := hi
  let z := eval q (map (Int.castRingHom qbar) f)
  have hz (σ : qbar →+* ℂ) :
      σ z = eval (σ ∘ q) (map (Int.castRingHom ℂ) f) := by
    unfold z
    rw [map_eval, map_map, Subsingleton.elim (σ.comp _) (Int.castRingHom ℂ)]
  refine ⟨z, eval_mem (s := integralClosure ℤ qbar) ?_ (fun _ => isIntegral_root (hq _)),
    hz, fun σ => ?_⟩
  · intro d _
    rw [coeff_map]
    exact intCast_mem _ _
  · rw [hz]
    exact (norm_eval_le (fun i => (σ.toMonoidHom.isOfFinOrder (hq i)).norm_eq_one.le) _).trans hg.norm

end Tiny

/-! ## Probe -/

open Shape (Fits Price Full)
variable {O : Shape}

def cap (p : Pace L) : ℝ := (L : ℝ)^20 * p.light

def rate : ℝ := 1 / 10^8

theorem rate_pos : 0 < rate := by unfold rate; positivity

/-- Parametric trim certificate, sized under the cap. -/
structure Trim (p : Pace L) (B : O.Idx → Parametric L P) : Prop where
  tiny (z) : Tiny (B z) (cap p)
  cheap (q : P → ℂ) (x : Vars L → ℂ) :
    Price L (eval x ∘ (eval (C ∘ q) ∘ B)) (O.gather - 1)

/-- A small integral probe of a full target. -/
structure Probe (p : Pace L) (t : O.Idx → ℂ) {k : ℕ}
    (f : (Fin k → O.Idx) → ℤ) : Prop where
  small : Boost.SmallProbe p f
  ne : splitDot f 0 t t ≠ 0
  vanish {P : Type} {B : O.Idx → Parametric L P} (h : Trim p B)
      (q : P → ℂ) (x : Vars L → ℂ) (y : O.Idx → ℂ) :
    PairVanishes f rate (eval x ∘ (eval (C ∘ q) ∘ B)) y

private def atomSet (L : ℕ) (O : Shape) (b c : ℝ) : Set (O.Idx → ℂ) :=
  {v | ∃ t, Atom (Price L) b c t ∧ v = (algebraMap qbar ℂ) ∘ t}

theorem cap_nonneg (p : Pace L) : 0 ≤ cap p := by
  have := p.light_pos
  unfold cap
  positivity

private theorem atom_grid {c : ℝ} {g : O.Idx → MvPolynomial P ℂ}
    (hg : ∀ i, Tiny (g i) (cap p)) (h : ∀ x, Price L (eval x ∘ g) c) (x : P → ℂ) :
    eval x ∘ g ∈ zcl (atomSet L O (2 * cap p) c) := by
  refine mem_zcl_of_grid g _ (fun _ =>
    (infinite_roots qbar).image (algebraMap qbar ℂ).injective.injOn) ?_ x
  intro y hy
  choose q hq hqy using hy
  choose t hi he hb using fun i => (hg i).roots hq
  have e (σ : qbar →+* ℂ) : σ ∘ t = eval (σ ∘ q) ∘ g :=
    funext fun i => he i σ
  refine ⟨t, ⟨hi, fun σ i => (hb i σ).trans ?_, fun σ => ?_⟩, ?_⟩
  · exact Shape.exp_le_two_rpow (by have := cap_nonneg p; positivity) le_rfl
  · rw [e]
    exact h _
  · rw [e, show algebraMap qbar ℂ ∘ q = y from funext hqy]

private theorem flat_eval (q : P → ℂ) (x : Vars L → ℂ)
    (g : Parametric L P) :
    eval (Sum.elim q x) ((sumAlgEquiv ℂ P (Vars L)).symm g) =
      eval x (eval (C ∘ q) g) := by
  unfold eval
  rw [← eval₂Hom_sumAlgEquiv, AlgEquiv.apply_symm_apply]
  change eval₂Hom (eval x) q g = eval x (eval (C ∘ q) g)
  rw [map_eval, show eval x ∘ (C ∘ q) = q from funext fun _ => eval_C _, eval_map]
  rfl

private theorem trim_zcl {B : O.Idx → Parametric L P} (h : Trim p B)
    (q : P → ℂ) (x : Vars L → ℂ) :
    eval x ∘ (eval (C ∘ q) ∘ B) ∈ zcl (atomSet L O (2 * cap p) (O.gather - 1)) := by
  let g := (sumAlgEquiv ℂ P (Vars L)).symm ∘ B
  have e a b : eval (Sum.elim a b) ∘ g = eval b ∘ (eval (C ∘ a) ∘ B) :=
    funext fun _ => flat_eval ..
  rw [← e]
  refine atom_grid (g := g) (fun i => (h.tiny i).flat) (fun y => ?_) _
  rw [← Sum.elim_comp_inl_inr y, e]
  exact h.cheap _ _

private theorem all_zcl (p : Pace L) (y : O.Idx → ℂ) :
    y ∈ zcl (atomSet L O (2 * cap p) (O.gather + 1)) := by
  rw [← show eval y ∘ X = y from funext fun _ => eval_X _]
  exact atom_grid (g := X) (fun _ => (Tiny.var _).mono (cap_nonneg _)) (fun _ =>
    (Shape.price_gather _ _).mono (by simp)) _

theorem light_one (p : Pace L) : 1 ≤ p.light :=
  (show (1:ℝ) ≤ p.T by exact_mod_cast p.T_pos).trans p.T_le_light

private theorem ample (p : Pace L) (hL : 2 ≤ (L : ℝ)) :
    10^6 * (2 * cap p) ≤ Boost.budget p := by
  have := p.light_pos
  rw [← mul_assoc, cap, Boost.budget, ← mul_assoc, show 100 = 80 + 20 from rfl, pow_add]
  gcongr
  exact le_trans (by norm_num : (10:ℝ)^6 * 2 ≤ 2^80) (by gcongr)

theorem cap_le (p : Pace L) (hL : 2 ≤ (L : ℝ)) : cap p ≤ Boost.budget p := by
  linarith only [ample p hL, cap_nonneg p]

private theorem two_le_exp {x : ℝ} (hx : 0 ≤ x) : (2:ℝ)^x ≤ exp x := by
  nth_rw 2 [← one_mul x]
  rw [Real.exp_mul]
  exact Real.rpow_le_rpow (by norm_num) (by linarith [Real.add_one_le_exp 1]) hx

open Filter

/-- Tensor pricing makes testing probes. -/
theorem probe [Multiplicity] (hL : 2 ≤ (L : ℝ))
    {t : O.Idx → ℂ} (ht : Full L t) (hs : Fits O (cap p)) :
    ∃ k f, Probe p t (k := k) f := by
  classical
  obtain ⟨y, rfl⟩ : ∃ y : O.Idx → ℤ, t = (fun i => (y i : ℂ)) := by
    refine ⟨fun i => if t i = 0 then 0 else 1, funext fun i => ?_⟩
    rcases ht.target.zero_or_one i with e|e <;> simp [e]
  have := cap_nonneg p
  have hb : 100 ≤ 2 * cap p := by
    unfold cap
    refine le_trans (by norm_num : (100:ℝ) ≤ 2 * (2^20 * 1)) ?_
    gcongr
    exact light_one p
  have big (x) := (Shape.price_gather L x).mono (by simp : O.gather ≤ O.gather + 1)
  have hc : (Nat.card O.Idx : ℝ) ≤ (2:ℝ)^(2 * cap p) := by
    rw [Nat.card_eq_fintype_card]
    exact le_trans hs (Shape.exp_le_two_rpow (by positivity) le_rfl)
  have ev := Multiplicity.exists_sep ht.target (Shape.width_layout ..) hb hc
    zero_lt_one le_rfl le_rfl le_rfl big rate_pos.le (by norm_num [rate]) (by
      rw [show rate = (1/10000)^2 by norm_num [rate], Real.sqrt_sq (by positivity)]
      norm_num)
  obtain ⟨k, hk, f, hf, hn, hv⟩ := ((eventually_gt_atTop 0).and ev).exists
  refine ⟨k, f, ⟨hk, hs.mono (cap_le p hL), fun i => (hf i).trans ?_⟩, ?_, ?_⟩
  · rw [mul_one, div_one]
    exact (two_le_exp (by positivity)).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (ample p hL) (Nat.cast_nonneg _)))
  · change splitDot f 0 (Int.castRingHom ℂ ∘ y) (Int.castRingHom ℂ ∘ y) ≠ 0
    rw [← map_splitDot]
    exact Int.cast_ne_zero.mpr hn
  · intro P B h q x d
    apply PairVanishes.of_zcl_left (trim_zcl h q x)
    rintro _ ⟨a, ha, rfl⟩
    apply PairVanishes.of_zcl_right (all_zcl p d)
    rintro _ ⟨b, hb, rfl⟩
    exact (hv _ _ ha hb).map _

/-! ## The abstract engine -/

variable {n τ : Type} [Fintype n] [DecidableEq n]

abbrev wind (e : n ↪ Lane L) (m : Matrix n n ℂ) : Pol L →ₐ[ℂ] Pol L :=
  pump e (fun _ => m)

theorem unwind (e : n ↪ Lane L) {m : Matrix n n ℂ} (h : IsUnit m) (f : Pol L) :
    wind e m⁻¹ (wind e m f) = f := by
  unfold wind
  rw [pump_pump, show (fun _ : Samples L => m) * (fun _ => m⁻¹) = 1 by
    funext i; exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h), pump_one]

structure Chart (n τ : Type) [Fintype n] [DecidableEq n] where
  views : (qbar →+* ℂ) → τ → Prop
  high : Matrix n n ℂ
  low : τ → Matrix n n ℂ
  unit (t) : IsUnit (low t)

structure Maker (p : Pace L) (c : Chart n τ)
    (next : (O.Idx → Pol L) → Prop) (A : O.Idx → Parametric L P) : Prop where
  tiny (z) : Tiny (A z) (cap p)
  deform (e : n ↪ Lane L) (q : P → qbar) (hq : ∀ a, IsOfFinOrder (q a)) :
    Boost.Deform c.views (fun t Z => next (wind e (c.low t)⁻¹ ∘ Z))
      (Boost.height p) (Boost.precision p)
      (wind e c.high ∘ (eval (fun a => C (q a : ℂ)) ∘ A))
  trim (t : Finset (Lane L)) (ht : t.card ≤ L^3) :
    ∃ B : O.Idx → Parametric L P, Trim p B ∧
      ∀ (q : P → ℂ) z, Discard p t (eval (C ∘ q) (A z) - eval (C ∘ q) (B z))

def Makes (p : Pace L) (c : Chart n τ) (next : (O.Idx → Pol L) → Prop)
    (T : O.Idx → Pol L) : Prop :=
  ∀ G : O.Idx → Pol L,
    ∃ (P : Type) (A E : O.Idx → Parametric L P) (q : P → Pol L),
      eval q ∘ A = T ∧ eval q ∘ E = G ∧ Maker p c next A ∧
      (∀ z, Tiny (E z) (cap p))

structure Engine (p : Pace L) (c : Chart n τ)
    (pool : ℕ → (O.Idx → Pol L) → Prop) : Prop where
  fits : Fits O (cap p)
  launch : ∃ t : O.Idx → ℂ, Full L t ∧ t ∈ closure
    {y | ∃ T, pool 0 T ∧ (∀ z, Limited p (T z)) ∧ ∃ x, eval x ∘ T = y}
  step (s) (hs : s < depth L) (T) (hT : pool s T) : Makes p c (pool (s+1)) T

def Runs (p : Pace L) (c : Chart n τ) : Prop :=
  ∃ (O : Shape) (pool : ℕ → (O.Idx → Pol L) → Prop), Engine p c pool

open Arith NumberField

variable {K : Type} [Field K] [NumberField K] {i : RootI K}
  {cmp : Comparison K n} {S : Marks K}

def chart (D : KeyData i cmp S) (h : ℕ) {l : ℕ} (hl : 0 < l) :
    Chart n (InfinitePlace K × S) where
  views := D.views
  high := D.High h
  low := D.Low l
  unit := D.unit_Low hl

private theorem toSmall {A : O.Idx → Parametric L P} (hL : 2 ≤ (L : ℝ))
    (h : ∀ z, Tiny (A z) (cap p)) : Boost.SmallFamily p A :=
  ⟨fun z => ((h z).mono (cap_le p hL)).norm, fun z => (h z).int⟩

/-- Engine impossible with sufficient boosting. -/
theorem no_runs [Multiplicity] (D : KeyData i cmp S) (h : ℕ) {l : ℕ} (hl : 0 < l) :
    ∀ᶠ L in atTop, ∀ p : Pace L,
      Boost.Works D h l p → ¬Runs p (chart D h hl) := by
  classical
  have : Nonempty n := ⟨D.k⟩
  filter_upwards [eventually_ge_atTop 2, Walk.obstruction D.κ_pos D.mean, slack rate_pos] with
    L hL hobs hslack p hb
  have hL' : 2 ≤ (L : ℝ) := by exact_mod_cast hL
  rintro ⟨O, pool, he⟩
  obtain ⟨t, ht, ht'⟩ := he.launch
  obtain ⟨k, f, hf⟩ := probe hL' ht he.fits
  apply hobs p k hf.small.pos (fun s α =>
    ∃ j T G, Within L k s j ∧ pool s T ∧ Signal f j T G α)
  constructor
  · have ho : IsOpen {y : O.Idx → ℂ | splitDot f 0 y y ≠ 0} :=
      isOpen_ne_fun (by simp only [splitDot_zero]; fun_prop) continuous_const
    obtain ⟨_, hne, T, hT, hlim, x, rfl⟩ := mem_closure_iff.mp ht' _ ho hf.ne
    obtain ⟨α, ha⟩ : ∃ α, Signal f 0 T T α := by
      by_contra! hn
      apply hne
      rw [← map_splitDot, show splitDot f 0 T T = 0 from MvPolynomial.ext _ _ fun α =>
        (not_not.mp (hn α)).trans (coeff_zero_apply α).symm, map_zero]
    exact ⟨_, ⟨_, _, _, Within.start, hT, ha⟩, ha.light hlim⟩
  · rintro s hs α ⟨j, T, G, hj, hT, ha⟩ hlight
    obtain ⟨P, A, E, q, rfl, rfl, hm, hE⟩ := he.step s hs _ hT G
    obtain ⟨β, hle, hβ⟩ := ha.detach
    refine ⟨_, hle, ?_, ?_⟩
    · by_contra! hcard
      obtain ⟨B, hB, hd⟩ := hm.trim _ hcard
      obtain ⟨q', hq⟩ := hβ.specialize
      exact hq.no_trim hslack hs.le hj (hf.vanish hB q') (hd q')
    · intro e he
      obtain ⟨u, X, E', j', γ, hpool, hγ, hj', hg, hbias⟩ :=
        hb.boost e hf.small (toSmall hL' hm.tiny) (toSmall hL' hE) _ (hm.deform e)
          he (hlight.mono hle) hβ
      refine ⟨_, _, ⟨_, X, _, hj.succ hj', ?_, hγ⟩, hg, hbias⟩
      exact (show wind e (D.Low l u)⁻¹ ∘ (wind e (D.Low l u) ∘ X) = X from
        funext fun _ => unwind e (D.unit_Low hl _) _) ▸ hpool

private theorem pace_freq {D : KeyData i cmp S} (h : D.Unbounded) (L : ℕ) :
    ∃ᶠ p in fast L, ∀ j, ∃ X, D.Sample (p.w j) X := by
  rw [fast, frequently_comap, frequently_atTop]
  intro b
  let T := b+1
  have ht : 0 < T := Nat.succ_pos _
  have ht' : T ≤ T^10 := Nat.le_self_pow (by decide) _
  obtain ⟨w, X, hX, hw, hsep⟩ := h.spaced (m L) (T^10)
  refine ⟨T, Nat.le_succ _, {
    T := T
    w := w
    D j := (∏ k ∈ Finset.univ.erase j, w k) * (T.factorial * T^10)
    N := (∏ k, w k) * (T.factorial * T^10)
    T_pos := ht
    N_eq := ?_
    w_lb j := by exact_mod_cast hw j
    D_lb := ?_
    sep := ?_
    div := ?_
  }, rfl, fun j => ⟨_, hX j⟩⟩
  · intro j
    rw [← mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
  · intro j
    rw [← mul_assoc]
    exact Nat.le_mul_of_pos_left _
      (mul_pos (Finset.prod_pos fun k _ => (hX k).pos) T.factorial_pos)
  · intro j k hjk
    refine le_trans (Nat.mul_le_mul_right _ ht') ?_
    exact_mod_cast hsep _ _ hjk
  · intro d hd hdt j
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (Nat.dvd_factorial (Nat.pos_of_ne_zero hd) hdt) _) _

theorem obstruction [Multiplicity] [Boost.Results] (D : KeyData i cmp S)
    {h l : ℕ} (hh : 0 < h) (hl : 0 < l)
    (heng : ∀ᶠ L in atTop, ∀ᶠ p in fast L, Runs p (chart D h hl)) :
    ¬D.Unbounded := by
  intro hu
  obtain ⟨L, hn, hb, he⟩ :=
    ((no_runs D h hl).and ((Boost.Results.works D hh hl).and heng)).exists
  obtain ⟨p, hp, hb, he⟩ := ((pace_freq hu L).and_eventually (hb.and he)).exists
  exact hn p (hb hp) he

end OAI.NumberTheory.Transcendence.CurvePeriods.Descent
