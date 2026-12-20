module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Shape
public import OAI.NumberTheory.RankCircuits.XL.Auto.Residue
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveTorsion
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.J

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open FieldChart
open Nat (Primes)

/-- Contains all Nth roots of unity. -/
def HasRoots (K : Subfield ℂ) (N : ℕ) : Prop := ∀ x : ℂ, x^N = 1 → x ∈ K

lemma HasRoots.mono {K L : Subfield ℂ} {N : ℕ} (h : HasRoots K N)
    (hle : K ≤ L) : HasRoots L N := fun x hx => hle (h x hx)

lemma HasRoots.of_dvd {K : Subfield ℂ} {m n : ℕ} (h : HasRoots K n) (d : m ∣ n) :
    HasRoots K m := by
  obtain ⟨t, rfl⟩ := d
  exact fun x hx => h x (by rw [pow_mul, hx, one_pow])

lemma HasRoots.top (N : ℕ) : HasRoots ⊤ N := fun _ _ => trivial

lemma HasRoots.of_primitive {K : Subfield ℂ} {N : ℕ} [NeZero N] {ζ : ℂ}
    (h : IsPrimitiveRoot ζ N) (hk : ζ ∈ K) : HasRoots K N := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := h.eq_pow_of_pow_eq_one hx
  exact pow_mem hk i

/-- Klein j in the tower. -/
def jX : X := shape OAI.NumberTheory.Transcendence.MixedTate.Elliptic.j

/-- The test for a horizontal place to be a cusp. -/
def Cusp (v : AbsoluteValue X ℝ) : Prop := 1 < v jX

/-- Levels used here as a rational base curve. -/
def Pedestal (b : ℕ) : Prop := b = 3 ∨ b = 4

lemma Pedestal.large {b : ℕ} (h : Pedestal b) : 3 ≤ b := by
  rcases h with rfl | rfl <;> decide

namespace FieldChart

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

/-- Two-entry column. -/
abbrev Col (N : ℕ) := ZMod N × ZMod N

/-- Torsion convention: column (a,b) ↔ (a−bτ)/N. -/
def asRow {N : ℕ} (P : Col N) : Row N := ![-P.2, P.1]

def tx {N : ℕ} (P : Col N) := torsion 2 (asRow P)

/-- Ratio of differences of x-coordinates. -/
def ratio {N : ℕ} (P Q R S : Col N) : X :=
  shape ((tx P - tx Q) / (tx R - tx S))

/-- Include into M-torsion when N divides M. -/
def enlarge {N : ℕ} (M : ℕ) (P : Col N) : Col M :=
  let d : ZMod M := ↑(M / N)
  (d * (P.1.val : ZMod M), d * (P.2.val : ZMod M))

end FieldChart

/-- For b=3 or 4: a modular function with single simple pole at infinity. -/
def haupt : ℕ → X :=
  stopDelta fun b => @ratio b (1,1) (1,0) (1,1) (0,1)

/-- Its finite cusp values. -/
def tips : ℕ → Set ℂ :=
  stopDelta fun b => {c | ∃ v, XPlace v ∧ Cusp v ∧ v (haupt b - constX c) < 1}

lemma mem_tips {b} {c} : c ∈ tips b ↔
    ∃ v, XPlace v ∧ Cusp v ∧ v (haupt b - constX c) < 1 := by
  rw [tips, stopDelta_eq]; rfl

/-- Standard parameters at cusps of the base curve. -/
def Edge (b : ℕ) (t : X) : Prop :=
  t = (haupt b)⁻¹ ∨ ∃ c ∈ tips b, t = haupt b - constX c

lemma Edge.tip {b} {c} (h : c ∈ tips b) : Edge b (haupt b - constX c) :=
  Or.inr ⟨c, h, rfl⟩

lemma Edge.inv_haupt {b} : Edge b (haupt b)⁻¹ := Or.inl rfl

/-- Characteristic-q reduction for a valuation on constants. -/
structure Reduces (v : AbsoluteValue ℂ ℝ) (q : Primes) : Prop where
  nonarch : IsNonarchimedean v
  small : v q.val < 1

/-- Specification of Gauss on the q-expansion generators. -/
def FieldChart.OnShapes (v : AbsoluteValue ℂ ℝ) (w : AbsoluteValue X ℝ) : Prop :=
  IsNonarchimedean w ∧ ∀ g, Works g →
    IsGreatest (Set.range fun i => v ((qxp (shape g)).coeff i)) (w (shape g))

/-- Gauss absolute value associated to v. For nonarchimedean v;
properties to be proved. -/
def gaussV (v : AbsoluteValue ℂ ℝ) : AbsoluteValue X ℝ := by
  classical
  letI : Nonempty (AbsoluteValue X ℝ) := ⟨AbsoluteValue.trivial⟩
  exact Classical.epsilon (OnShapes v)

lemma FieldChart.gaussV_spec {v} (h : ∃ w, OnShapes v w) : OnShapes v (gaussV v) :=
  Classical.epsilon_spec h

namespace FieldChart

/-- Reduction mod q^n of a q-adic column. -/
def resCol (q : Primes) (n : ℕ) (T : ℤ_[q] × ℤ_[q]) : Col (q.val ^ n) :=
  (Auto.residue q n T.1, Auto.residue q n T.2)

/-- Factor controlling Gauss norm (zero at P=0). -/
def dewdrop {N : ℕ} [NeZero N] (P : Col N) : ℂ :=
  if P.2 = 0 then 1 - ZMod.stdAddChar P.1 else 1

end FieldChart

/-- For q not dividing b, a coordinate of a q^n-torsion point T.
Use third-party b-torsion to normalize, also to translate (the latter
helps make the difference formula clean). -/
def tooth : ℕ → (q : Primes) → ℕ → (ℤ_[q] × ℤ_[q]) → X :=
  stopDelta fun b q n T =>
    let M := b * q.val ^ n
    let A := @enlarge b M (1,0)
    let D := @enlarge b M (0,1)
    ratio (A + enlarge M (resCol q n T)) A D A

/-- q-power torsion version of `dewdrop`. -/
def dew (q : Primes) (n : ℕ) (T : ℤ_[q] × ℤ_[q]) : ℂ :=
  dewdrop (resCol q n T)

lemma dew_eq (q : Primes) (n : ℕ) (T : ℤ_[q] × ℤ_[q]) :
    dew q n T =
      if Auto.residue q n T.2 = 0 then 1 - ZMod.stdAddChar (Auto.residue q n T.1) else 1 := rfl

lemma tooth_congr (b : ℕ) (q : Primes) (n : ℕ) {S T : ℤ_[q] × ℤ_[q]}
    (h₁ : Auto.residue q n S.1 = Auto.residue q n T.1)
    (h₂ : Auto.residue q n S.2 = Auto.residue q n T.2) :
    tooth b q n S = tooth b q n T := by
  have h : resCol q n S = resCol q n T := Prod.ext h₁ h₂
  rw [tooth, stopDelta_eq]
  simp only [h]

lemma dew_eq_zero {q : Primes} {n : ℕ} {T : ℤ_[q] × ℤ_[q]} :
    dew q n T = 0 ↔ Auto.residue q n T.1 = 0 ∧ Auto.residue q n T.2 = 0 := by
  rw [dew_eq]
  split
  next h =>
    rw [and_iff_left h, sub_eq_zero, eq_comm,
      ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q.val ^ n)), ZMod.injective_stdAddChar.eq_iff]
  next h => simp [h]

/-- The unit ball induced on a subfield, as an ambient set. -/
def closedUnit (L : Subfield X) (v : AbsoluteValue X ℝ) : Set X :=
  {x | x ∈ L ∧ v x ≤ 1}

/-- Valuation and base-curve API before considering the actions. Proof
target, not declared here as an instance. -/
class Passive : Prop where
  based_fg (f : X) : ∃ s : Set ℂ, s.Finite ∧ f ∈ based (Subfield.closure s)
  jX_mem (K : Subfield ℂ) : jX ∈ fiber 1 K
  jX_transcendental : Transcendental ℂ jX

  residue {w} (hw : XPlace w) {f} (hf : w f ≤ 1) :
    ∃ c, w (f - constX c) < 1
  nontriv_full {w} (hw : XPlace w) (N : ℕ) : ∃ f ∈ full N, 1 < w f
  uniformizer {w} (hw : XPlace w) {N} (hN : 3 ≤ N) {K} (hK : HasRoots K N)
      (h : ∃ f ∈ fiber N K, 1 < w f) :
    ∃ t ∈ fiber N K, t ≠ 0 ∧ w t < 1 ∧
      ∀ f ∈ full N, f ≠ 0 → ∃ i : ℤ, w f = w t ^ i
  finite_support {f : X} (hf : f ≠ 0) {N} (hN : 0 < N) :
    (closedUnit (full N) '' {w | XPlace w ∧ w f ≠ 1}).Finite
  constant {f : X} (h : ∀ w, XPlace w → w f ≤ 1) : ∃ c, f = constX c

  gauss_nonarch {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v) : IsNonarchimedean (gaussV v)
  gauss_const {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v) (c : ℂ) : gaussV v (constX c) = v c
  gauss_value {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v) {K f} (hf : f ∈ based K) :
    ∃ c ∈ K, gaussV v f = v c

  haupt_mem {b} (hb : Pedestal b) {K} (hK : HasRoots K b) :
    haupt b ∈ fiber b K
  tips_mem {b} (hb : Pedestal b) {K} (hK : HasRoots K b) {c} (hc : c ∈ tips b) : c ∈ K
  tips_zero {b} (hb : Pedestal b) : 0 ∈ tips b
  tips_finite {b} (hb : Pedestal b) : (tips b).Finite
  cusp_iff {b} (hb : Pedestal b) {w} (hw : XPlace w) :
    Cusp w ↔ ∃ t, Edge b t ∧ w t < 1

  edge_transcendental {b} (hb : Pedestal b) {t} (ht : Edge b t) : Transcendental ℂ t
  polynomial {b} (hb : Pedestal b) {t} (ht : Edge b t)
      {K} (hK : HasRoots K b) {f} (hf : f ∈ fiber b K)
      (h : ∀ w, XPlace w → w t ≤ 1 → w f ≤ 1) :
    ∃ P : Polynomial ℂ, (∀ i, P.coeff i ∈ K) ∧ f = Polynomial.aeval t P
  rational {b} (hb : Pedestal b) {t} (ht : Edge b t)
      {K} (hK : HasRoots K b) {f} (hf : f ∈ fiber b K) :
    ∃ P Q : Polynomial ℂ, (∀ i, P.coeff i ∈ K) ∧ (∀ i, Q.coeff i ∈ K) ∧ Q ≠ 0 ∧
      f = Polynomial.aeval t P / Polynomial.aeval t Q

  tips_diff {b} (hb : Pedestal b) {v q} (hv : Reduces v q) (hq : ¬ q.val ∣ b)
      {c d} (hc : c ∈ tips b) (hd : d ∈ tips b) (hne : c ≠ d) :
    v (c-d) = 1
  gauss_edge {b} (hb : Pedestal b) {v q} (hv : Reduces v q) (hq : ¬ q.val ∣ b)
      {t} (ht : Edge b t) :
    gaussV v t = 1 ∧ ∀ c, 1 ≤ gaussV v (t - constX c)

  tooth_mem {b} (hb : Pedestal b) {q : Primes} (hq : ¬ q.val ∣ b)
      (n : ℕ) {K} (hK : HasRoots K (b * q.val ^ n)) (T) :
    tooth b q n T ∈ fiber (b * q.val ^ n) K
  tooth_zero {b} (hb : Pedestal b) {q : Primes} (hq : ¬ q.val ∣ b) (n : ℕ) :
    tooth b q n 0 = 0
  tooth_step {b} (hb : Pedestal b) {q : Primes} (hq : ¬ q.val ∣ b) (n : ℕ) (T) :
    tooth b q (n+1) (q.val • T) = tooth b q n T
  gauss_tooth {b} (hb : Pedestal b) {v q} (hv : Reduces v q) (hq : ¬ q.val ∣ b)
      (n : ℕ) (S T) :
    gaussV v (tooth b q n S - tooth b q n T) = v (dew q n (S - T))
  tooth_unit {b} (hb : Pedestal b) {q : Primes} (hq : ¬ q.val ∣ b)
      (n : ℕ) (S T) (h : dew q n (S - T) ≠ 0) {w} (hw : XPlace w) (hc : ¬ Cusp w) :
    w (tooth b q n S - tooth b q n T) = 1

variable [Passive]

lemma haupt_edge {b} (hb : Pedestal b) : Edge b (haupt b) := by
  simpa only [map_zero, sub_zero] using Edge.tip (Passive.tips_zero hb)

namespace Edge

variable {b : ℕ} {t : X}

lemma mem_fiber (ht : Edge b t) (hb : Pedestal b) {K} (hK : HasRoots K b) :
    t ∈ fiber b K := by
  have h := Passive.haupt_mem hb hK
  rcases ht with rfl | ⟨c, hc, rfl⟩
  · exact inv_mem h
  · exact sub_mem h (constX_mem_fiber.mpr (Passive.tips_mem hb hK hc))

lemma ne_zero (ht : Edge b t) (hb : Pedestal b) : t ≠ 0 :=
  fun e => Passive.edge_transcendental hb ht (e.symm ▸ isAlgebraic_zero)

lemma unit (ht : Edge b t) (hb : Pedestal b) {w} (hw : XPlace w) (hc : ¬ Cusp w) :
    w t = 1 := by
  have h (x) (hx : Edge b x) : 1 ≤ w x :=
    not_lt.mp fun e => hc ((Passive.cusp_iff hb hw).mpr ⟨x, hx, e⟩)
  have hj : w (haupt b) = 1 := by
    have hi := h _ inv_haupt
    rw [map_inv₀, one_le_inv_iff₀] at hi
    exact hi.2.antisymm (h _ (haupt_edge hb))
  refine le_antisymm ?_ (h _ ht)
  rcases ht with rfl | ⟨c, _, rfl⟩
  · rw [map_inv₀, hj, inv_one]
  rw [sub_eq_add_neg]
  refine (hw.nonarch _ _).trans (max_le hj.le ?_)
  rw [w.map_neg]
  by_cases hn : c = 0
  · simp [hn]
  exact (hw.trivial _ hn).le

end Edge

lemma Horiz.to_fiber {N n : ℕ} {K} {f : X} (h : Horiz (full N) n f)
    (hN : 3 ≤ N) (hK : HasRoots K N) (hf : f ∈ based K) :
    Horiz (fiber N K) n f := by
  have hm := mem_fiber.mpr ⟨h.mem, hf⟩
  refine ⟨hm, h.ne, fun w hw => ?_⟩
  by_cases h₁ : w f = 1
  · exact ⟨1, one_mem _, by simpa only [one_pow, div_one]⟩
  have hn : ∃ x ∈ fiber N K, 1 < w x := by
    rcases lt_or_gt_of_ne h₁ with hh | hh
    · exact ⟨f⁻¹, inv_mem hm, by rw [map_inv₀, one_lt_inv₀ (w.pos h.ne)]; exact hh⟩
    exact ⟨f, hm, hh⟩
  obtain ⟨z, hz, hu⟩ := h.unit w hw
  by_cases hz₀ : z = 0
  · exact ⟨z, hz₀.symm ▸ zero_mem _, hu⟩
  obtain ⟨t, ht, _, _, hgen⟩ := Passive.uniformizer hw hN hK hn
  obtain ⟨i, hi⟩ := hgen z hz hz₀
  refine ⟨t ^ i, zpow_mem ht i, ?_⟩
  rw [map_div₀, map_pow] at hu ⊢
  rw [map_zpow₀, ← hi, hu]

end OAI.NumberTheory.RankCircuits.XL.Analytic
