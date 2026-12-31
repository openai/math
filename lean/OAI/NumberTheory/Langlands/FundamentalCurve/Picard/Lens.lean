module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Picard.Branch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Family
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ArithEvalGap

/-!
# Looking down a branch at an evaluation

Metric properties needed from specialization to the evaluated duration window
(end at zero). Also upgrade sensor-gap estimates, recorded by sector, to
expectation estimates in the evaluation probability.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Picard
open ArithmeticIntersections Sensors _root_.MeasureTheory

variable {B : Base} {F : GField}
variable {p : Nat.Primes}

def ray (A : B.R.Bundle) (e : (B.prime p).Eval) (d : ℝ)
    (X Y : A.Cut) : ℝ :=
  e.gap ((B.prime p).canSpec.sp (-d) 0 A X)
    ((B.prime p).canSpec.sp (-d) 0 A Y)

def rays (A : B.R.Bundle) (e : (B.prime p).Eval) (d : ℝ)
    (X Y : A.Cut) : ℝ :=
  ray A e d X Y + ray A e d Y X

lemma ray_cont (A : B.R.Bundle) (d : ℝ) (X Y : A.Cut) :
    Continuous fun e : (B.prime p).Eval => ray A e d X Y :=
  Arith.Place.Eval.continuous_gap ..

lemma rays_cont (A : B.R.Bundle) (d : ℝ) (X Y : A.Cut) :
    Continuous fun e : (B.prime p).Eval => rays A e d X Y :=
  (ray_cont ..).add (ray_cont ..)

def cell (B : Base) (F : GField) (p : Nat.Primes) (w : FinPlace F) :=
  {e : (B.prime p).Eval | B.sector p e F = w}

structure Lens (B : Base) : Prop where
  nonneg {p : Nat.Primes} (A : B.R.Bundle) (e : (B.prime p).Eval) (d : ℝ)
    (X Y : A.Cut) : 0 ≤ ray A e d X Y
  triangle {p : Nat.Primes} (A : B.R.Bundle) (e : (B.prime p).Eval) (d : ℝ)
    (X Y Z : A.Cut) : ray A e d X Z ≤ ray A e d X Y + ray A e d Y Z
  short {p : Nat.Primes} (A : B.R.Bundle) (e : (B.prime p).Eval) {d t : ℝ}
    (X Y : A.Cut) : 0 < d → d ≤ t → ray A e d X Y ≤ ray A e t X Y
  le {p : Nat.Primes} (A : B.R.Bundle) (e : (B.prime p).Eval) {d : ℝ}
    (X Y : A.Cut) : 0 < d → rays A e d X Y ≤ d * dist X Y
  sector {F : GField} (f : Family B F) (p : Nat.Primes)
    (w : FinPlace F) (hp : w.p = p) {d : ℝ} (hd : 0 < d)
    (X Y : f.register.Cut) :
    (∫ e in cell B F p w, ray f.register e d X Y ∂(B.prime p).law) =
      w.toPlace.weight * f.dir w d X Y
  loss (A : B.R.Bundle) (p : Nat.Primes) {d C : ℝ} {X Y : A.Cut} :
    A.Neutral → 0 < d → A.Rational X → A.Rational Y →
    -(A.d X).toReal ≤ C → -(A.d Y).toReal ≤ C →
    (∫ e, (d * dist X Y - rays A e d X Y) ∂(B.prime p).law) ≤ 4 * C

lemma rays_symm (A : B.R.Bundle) (e : (B.prime p).Eval) (d : ℝ)
    (X Y : A.Cut) : rays A e d X Y = rays A e d Y X :=
  add_comm ..

lemma Lens.tri (r : Lens B) (A : B.R.Bundle) (e : (B.prime p).Eval) (d : ℝ)
    (X Y Z : A.Cut) : rays A e d X Z ≤ rays A e d X Y + rays A e d Y Z := by
  unfold rays
  linarith [r.triangle A e d X Y Z, r.triangle A e d Z Y X]

variable (f : Family B F) (z : Z F) (l : ℝ)

def glare (w : FinPlace F) (a : ℕ) (e : (B.prime p).Eval) : ℝ :=
  let z' := z + a • Δ w
  let t := time z w
  (ray f.register e (l*t) (f.cut z l) (f.base z') +
    ray f.register e (l*t) (f.cut z' l) (f.base z)) / t

lemma glare_cont (w : FinPlace F) (a : ℕ) :
    Continuous (glare (p := p) f z l w a) :=
  ((ray_cont ..).add (ray_cont ..)).div_const _

namespace Lens

variable {l} (r : Lens B) (w : FinPlace F) (a : ℕ)
include r

lemma glare_integral (hp : w.p = p) (hl : 0 < l) :
    (∫ e in cell B F p w, glare f z l w a e ∂(B.prime p).law) =
      w.toPlace.weight * f.gap z l w a := by
  unfold glare Family.gap
  dsimp only
  have hd := mul_pos hl (time_pos z w)
  rw [integral_div, integral_add, r.sector f p w hp hd, r.sector f p w hp hd]
  · ring
  all_goals exact (ray_cont ..).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma glare_nonneg (e : (B.prime p).Eval) :
    0 ≤ glare f z l w a e :=
  div_nonneg (add_nonneg (r.nonneg ..) (r.nonneg ..)) (time_pos ..).le

variable {f}

lemma rays_glare {γ C} (hf : f.Valid γ C) (hl : l ∈ Set.Icc (0 : ℝ) 1)
    (e : (B.prime p).Eval) {d} (hd : 0 < d) (hd' : d ≤ l * time z w) :
    rays f.register e d (f.base z) (f.base (z + a • Δ w)) ≤
      glare f z l w a e * time z w + d * (2 * (C * l)) := by
  have h (x y : Z F) : ray f.register e d (f.base x) (f.base y) ≤
      d * (C * l) + ray f.register e (l * time z w) (f.cut x l) (f.base y) := by
    refine (r.triangle _ e d _ (f.cut x l) _).trans (add_le_add ?_ (r.short _ e _ _ hd hd'))
    calc
      _ ≤ rays f.register e d (f.cut x l) (f.base x) := le_add_of_nonneg_left (r.nonneg ..)
      _ ≤ _ := (r.le _ e _ _ hd).trans (mul_le_mul_of_nonneg_left (hf.near x hl) hd.le)
  unfold rays glare
  dsimp only
  rw [div_mul_cancel₀ _ (time_pos z w).ne']
  linarith [h z (z + a • Δ w), h (z + a • Δ w) z]

end Lens

open Classical in
def crown (B : Base) (F : GField) (p : Nat.Primes) :=
  (FinPlace.placesOver F p).filter fun w => p ∈ (B.artin F).retained ∧ w.q = w.p.val

lemma crown_iff (w : FinPlace F) :
    w ∈ crown B F p ↔ w.p = p ∧ p ∈ (B.artin F).retained ∧ w.q = w.p.val := by
  simp [crown]

variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]

lemma cell_meas (w : FinPlace F) : MeasurableSet (cell B F p w) :=
  ((B.isLocallyConstant_sector p F).isOpen_fiber w).measurableSet

def flare (e : (B.prime p).Eval) := glare f z l (B.sector p e F) 1 e

lemma flare_cont : Continuous (flare (p := p) f z l) := by
  refine continuous_iff_continuousAt.mpr fun e => ?_
  refine (glare_cont f z l (B.sector p e F) 1).continuousAt.congr ?_
  filter_upwards [(B.isLocallyConstant_sector p F).eventually_eq e] with x hx
  rw [flare, hx]

lemma crown_sel (e : (B.prime p).Eval) :
    B.sector p e F ∈ crown B F p ↔ e ∈ (branch B F).sel p := by
  rw [crown_iff, and_iff_right (B.p_sector ..)]
  exact and_congr_right fun h => (frob_iff B F ((B.p_sector ..).symm ▸ h)).1.symm

private lemma cost_pow (x t : ℝ) (ht : 0 < t) : x - t ≤ x ^ 16 / t ^ 15 := by
  rcases le_total x t with h|h
  · exact (sub_nonpos.mpr h).trans (by positivity)
  · rw [le_div_iff₀ (by positivity), pow_succ' x 15]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ ht.le h _) (by positivity) (ht.le.trans h)

variable {l}

lemma Lens.flare_cost (r : Lens B) (hl : 0 < l) {t : ℝ} (ht : 0 < t) :
    (∫ e in (branch B F).sel p, flare f z l e - t ∂(B.prime p).law) ≤
      ∑ w ∈ crown B F p, f.gap z l w 1 ^ 16 / t ^ 15 := by
  have hs : (branch B F).sel p = ⋃ w ∈ crown B F p, cell B F p w := by
    ext e
    rw [← crown_sel]
    simp only [Set.mem_iUnion, exists_prop]
    change _ ↔ ∃ i ∈ crown B F p, B.sector p e F = i
    simp
  have hi := (flare_cont (p := p) f z l).integrable_of_hasCompactSupport
    (μ := (B.prime p).law) (HasCompactSupport.of_compactSpace _)
  rw [hs, integral_biUnion_finset _ (fun _ _ => cell_meas _)]
  · refine Finset.sum_le_sum fun w hw => ?_
    have hp := ((crown_iff w).mp hw).1
    have hwgt : (B.prime p).law.real (cell B F p w) = w.toPlace.weight :=
      B.prob_sector p w hp
    have eq : Set.EqOn (flare f z l) (glare f z l w 1) (cell B F p w) := by
      intro e he
      rw [flare, (show B.sector p e F = w from he)]
    rw [integral_sub hi.integrableOn (integrable_const _),
      setIntegral_congr_fun (cell_meas _) eq, setIntegral_const, hwgt,
      r.glare_integral f z w 1 hp hl, smul_eq_mul, ← mul_sub, ← hwgt]
    refine (mul_le_mul_of_nonneg_left (cost_pow _ _ ht) measureReal_nonneg).trans ?_
    exact mul_le_of_le_one_left (by positivity) measureReal_le_one
  · intro w _ v _ hne
    exact Set.disjoint_left.mpr fun _ hw hv => hne (Eq.trans (Eq.symm hw) hv)
  · exact fun _ _ => (hi.sub (integrable_const _)).integrableOn

end OAI.NumberTheory.Langlands.FundamentalCurve.Picard
