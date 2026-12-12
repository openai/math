module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Descent.Walk
public import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPower
public import Mathlib.Basic.Complex.Basic
import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerEval
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.RootGrid
import OAI.NumberTheory.Transcendence.CurvePeriods.Core.Growth

/-!
# Signals

Detection by a nonzero monomial of a probe, or one of its
derivatives. Here are the support properties we use for this
notion (paper 6 §§i10–11, in dual form):

* Lightness of an initial signal;
* Stripping off parameter dependence (the monomial gets divided);
* If the probe vanishes to high multiplicity on a trimmed family,
  it cannot detect a monomial with concentrated loads. After translation
  from the trimmed tensor to the original, terms above that multiplicity
  involve too many copies of the expensive difference for their combined
  monomial to fit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Descent

open Pace MvPolynomial Tensor.Dual

variable {L : ℕ}

abbrev Pol (L : ℕ) := MvPolynomial (Vars L) ℂ

def load (p : Pace L) (s : Finset (Lane L)) : Mono L →+ ℝ where
  toFun α := ∑ l ∈ s, laneMass p.w α l
  map_zero' := by simp [laneMass]
  map_add' := by simp [laneMass_add, Finset.sum_add_distrib]

/-- Every support point has weight at least a. -/
def High (w : Mono L →+ ℝ) (f : Pol L) (a : ℝ) : Prop :=
  ∀ α ∈ f.support, a ≤ w α

namespace High
variable {w : Mono L →+ ℝ} {a b : ℝ} {f g : Pol L}
variable {I : Type} {s : Finset I} {F : I → Pol L}

theorem lower (h : High w f a) (hb : b ≤ a) : High w f b :=
  fun α hα => hb.trans (h α hα)

theorem bound {α : Mono L} (hα : α ∈ f.support) (h : High w f a) :
    a ≤ w α := h _ hα

theorem zero : High w 0 a := by simp [High]

theorem const (c : ℂ) : High w (C c) 0 := by
  intro α hα
  rw [eq_zero_of_mem_support_C hα, map_zero]

theorem sum (h : ∀ i ∈ s, High w (F i) a) : High w (∑ i ∈ s, F i) a := by
  intro α hα
  obtain ⟨i, hi, hm⟩ := mem_support_sum hα
  exact h i hi α hm

theorem mul (h : High w f a) (k : High w g b) :
    High w (f * g) (a + b) := by
  rintro α hα
  obtain ⟨_, h₁, _, h₂, rfl⟩ := mem_support_mul hα
  rw [map_add]
  exact add_le_add (h _ h₁) (k _ h₂)

theorem prod (h : ∀ i ∈ s, High w (F i) a) :
    High w (∏ i ∈ s, F i) (s.card * a) := by
  intro α hα
  obtain ⟨_, hm, rfl⟩ := mem_support_prod hα
  rw [map_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i hi => h i hi _ (hm i hi)

theorem mul_C (h : High w f a) (c : ℂ) : High w (f * C c) a :=
  (h.mul (const c)).lower (by simp)

variable {p : Pace L} {t : Finset (Lane L)}

theorem all (f : Pol L) : High (load p t) f 0 :=
  fun _ _ => Finset.sum_nonneg fun _ _ => laneMass_nonneg ..

theorem mul_any (h : High (load p t) f a) (g : Pol L) :
    High (load p t) (f * g) a :=
  (h.mul (all g)).lower (by simp)

theorem any_mul (g : Pol L) (h : High (load p t) f a) :
    High (load p t) (g * f) a :=
  ((all g).mul h).lower (by simp)

end High

/-- Support limit at launch. -/
abbrev Limited (p : Pace L) (f : Pol L) :=
  High (-load p Finset.univ) f (-((m L : ℝ)^2 * p.N))

/-- Difference allowed in trimming away from set t. -/
abbrev Discard (p : Pace L) (t : Finset (Lane L)) (f : Pol L) :=
  High (load p tᶜ) f (lam L * p.N)

variable {p : Pace L} {k : ℕ}

theorem light_side (p : Pace L) (k : ℕ) (α : Mono L) :
    load p (heavy p k α)ᶜ α ≤ r L * threshold p k := by
  unfold load
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  refine le_trans (Finset.sum_le_sum (g := fun _ => threshold p k) (fun l hl => ?_)) ?_
  · exact le_of_lt (by simpa [heavy] using hl)
  · rw [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by unfold threshold; positivity)
    exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))

variable {I P : Type} [Fintype I] {f : (Fin k → I) → ℤ} {j : ℕ} {α : Mono L}

/-- Monomial detected by a probe. -/
def Signal (f : (Fin k → I) → ℤ) (j : ℕ) (T E : I → Pol L) (α : Mono L) : Prop :=
  coeff α (splitDot f j T E) ≠ 0

theorem Signal.light {T E : I → Pol L} (h : Signal f 0 T E α)
    (hlim : ∀ i, Limited p (T i)) : Light p k α := by
  suffices hi : High (-load p Finset.univ) (splitDot f 0 T E) (-((m L : ℝ)^2 * k * p.N)) from
    neg_le_neg_iff.mp (hi _ (mem_support_iff.mpr h))
  classical
  rw [splitDot_zero]
  refine High.sum fun i _ => ?_
  rw [mul_comm, ← map_intCast (C : ℂ →+* Pol L)]
  have hr := High.prod (s := Finset.univ) (fun l _ => hlim (i l))
  refine (hr.mul_C _).lower ?_
  rw [Finset.card_univ, Fintype.card_fin]
  exact le_of_eq (by ring)

abbrev Parametric (L : ℕ) (P : Type) := MvPolynomial P (Pol L)

/-- A parameter coefficient has a signal. -/
def Detect (f : (Fin k → I) → ℤ) (j : ℕ) (T E : I → Parametric L P) (α : Mono L) : Prop :=
  ∃ d, coeff α (coeff d (splitDot f j T E)) ≠ 0

variable {A E : I → Parametric L P}

theorem Signal.detach {q : P → Pol L}
    (h : Signal f j (eval q ∘ A) (eval q ∘ E) α) :
    ∃ β, β ≤ α ∧ Detect f j A E β := by
  unfold Signal at h
  rw [← map_splitDot] at h
  rw [eval_eq] at h
  obtain ⟨d, _, hd⟩ := mem_support_sum (mem_support_iff.mpr h)
  obtain ⟨β, hb, _, _, rfl⟩ := mem_support_mul hd
  exact ⟨β, le_self_add, d, mem_support_iff.mp hb⟩

theorem Detect.specialize (h : Detect f j A E α) :
    ∃ q : P → ℂ, Signal f j (eval (C ∘ q) ∘ A) (eval (C ∘ q) ∘ E) α := by
  obtain ⟨d, h⟩ := h
  obtain ⟨q, _, hq⟩ := exists_root_norm_ge_coeff (splitDot f j A E) d (lcoeff ℂ α)
  use q
  unfold Signal
  rw [← map_splitDot]
  exact norm_pos_iff.mp ((norm_pos_iff.mpr h).trans_le hq)

variable {θ : ℝ} {B T G : I → Pol L}

private theorem vanish_poly (h : ∀ x : Vars L → ℂ, ∀ y, PairVanishes f θ (eval x ∘ B) y)
    (Y : I → Polynomial (Pol L)) :
    PairVanishes f θ (Polynomial.C ∘ B) Y := by
  intro s hs
  apply Polynomial.funext
  intro z
  change Polynomial.evalRingHom z _ = Polynomial.evalRingHom z _
  rw [map_zero, map_splitDot, show Polynomial.evalRingHom z ∘ (Polynomial.C ∘ B) = B
    by funext; simp]
  exact PairVanishes.of_grid (fun _ => Set.univ) (fun _ => Set.infinite_univ) (fun x _ => h x _) s hs

/-- Translation from B (of high multiplicity) to T (may detect the signal).
The mass of the signal must cover more than θk-j discarded copies. -/
theorem Signal.cost {t : Finset (Lane L)} (hsig : Signal f j T G α)
    (h : ∀ x : Vars L → ℂ, ∀ y, PairVanishes f θ (eval x ∘ B) y)
    (hd : ∀ i, Discard p t (T i - B i)) :
    (θ * k - j) * (lam L * p.N) < load p tᶜ α := by
  classical
  let D := T - B
  unfold Signal at hsig
  rw [show T = B + D by dsimp [D]; abel, splitDot_translate] at hsig
  obtain ⟨s, _, hs⟩ := mem_support_sum (mem_support_iff.mpr hsig)
  have hrate : θ * k < s := by
    by_contra! hle
    rw [vanish_poly h _ s hle] at hs
    simp at hs
  have := lam_pos L
  have := p.N_pos
  rw [coeff_splitDot] at hs
  refine (mul_lt_mul_of_pos_right (sub_lt_sub_right hrate (j:ℝ))
    (by positivity : 0 < lam L * p.N)).trans_le ?_
  refine High.bound hs ?_
  refine High.sum fun i _ => High.any_mul _ (High.sum fun u hu =>
    High.mul_any (High.sum fun v hv => High.any_mul _ ?_) _)
  obtain ⟨_, hcu⟩ := Finset.mem_powersetCard.mp hu
  obtain ⟨hvu, hcv⟩ := Finset.mem_powersetCard.mp hv
  have hprod := High.prod (F := fun l => D (i l)) (s := u \ v)
    (fun l _ => hd (i l))
  rwa [Finset.card_sdiff_of_subset hvu, Nat.cast_sub (Finset.card_le_card hvu),
    hcu, hcv] at hprod

/-- Order budget at step s. -/
def Within (L k s j : ℕ) : Prop :=
  (j : ℝ) ≤ s * (k / (m L : ℝ))

theorem Within.start : Within L k 0 0 := by simp [Within]

theorem Within.succ {s j' : ℕ} (h : Within L k s j)
    (h' : (j' : ℝ) ≤ j + k / (m L : ℝ)) : Within L k (s+1) j' := by
  rw [Within, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  exact h'.trans (add_le_add h le_rfl)

def Slack (L : ℕ) (θ : ℝ) : Prop :=
  (depth L : ℝ) / m L + lam L * r L ≤ θ

open Filter Topology in
theorem slack (hθ : 0 < θ) : ∀ᶠ L in atTop, Slack L θ := by
  unfold Slack depth r
  push_cast
  exact ((pow_little_m 8).tendsto_div_nhds_zero.add (lam_poly 5)).eventually
    (ge_mem_nhds (by simpa using hθ))

theorem Signal.no_trim (hsig : Signal f j T G α)
    (hslack : Slack L θ) {s : ℕ} (hs : s ≤ depth L) (hj : Within L k s j)
    (h : ∀ x : Vars L → ℂ, ∀ y, PairVanishes f θ (eval x ∘ B) y)
    (hd : ∀ i, Discard p (heavy p k α) (T i - B i)) : False := by
  apply (hsig.cost h hd).not_ge
  refine (light_side p k α).trans ?_
  have hrate : lam L * r L * k ≤ θ * k - j := by
    rw [le_sub_iff_add_le, add_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hslack (Nat.cast_nonneg k))
    rw [add_mul]
    refine add_le_add (le_trans hj ?_) le_rfl
    rw [mul_div_left_comm, mul_comm (k:ℝ)]
    gcongr
  have := lam_pos L
  exact le_of_eq_of_le (by unfold threshold; ring) (mul_le_mul_of_nonneg_right hrate (by positivity))

end OAI.NumberTheory.Transcendence.CurvePeriods.Descent
