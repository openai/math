module

public import OAI.NumberTheory.Langlands.ScoreLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Staves
public import OAI.NumberTheory.Langlands.Mills

/-!
# Exact costs of capsule samples

The Mills leading term times the score multiplier is always an upper bound,
pointwise in the microscope, uniformly over scores in all of ℝ. We give the
exact product cost and the ideal cost on leaves, chips and whole poses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Real Filter _root_.Topology

namespace Normal

/-- Mills tangent estimate. -/
lemma tail_peak {p : ℝ} (hp : 0 < p) (s : ℝ) :
    tail ((p^2+s)/p) ≤ leading p * exp (-s) := by
  let T (x : ℝ) := (p^2+x)/p
  let f x := leading p * exp (-x) - tail (T x)
  have hl : Tendsto f atTop (𝓝 0) := by
    have ht : Tendsto T atTop atTop :=
      (tendsto_atTop_add_const_left _ _ tendsto_id).atTop_div_const hp
    simpa using (tendsto_exp_neg_atTop_nhds_zero.const_mul (leading p)).sub
      (tail_tendsto.comp ht)
  let f' x := leading p * (exp (-x) * -1) - -density (T x) * (1/p)
  have hd x : HasDerivAt f (f' x) x :=
    ((hasDerivAt_id' x).neg.exp.const_mul _).sub <|
      (tail_deriv _).comp x (((hasDerivAt_id' x).const_add _).div_const _)
  have ha : Antitone f := by
    apply antitone_of_hasDerivAt_nonpos hd
    intro x
    have h : density (T x) ≤ density p * exp (-x) := by
      unfold T; rw [density_move hp]
      apply mul_le_of_le_one_right (mul_nonneg (density_pos _).le (by positivity))
      rw [exp_le_one_iff,neg_div]
      exact neg_nonpos.mpr (by positivity)
    change f' x ≤ 0
    unfold f' leading
    simp only [div_eq_mul_inv]
    linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ p⁻¹)]
  exact sub_nonneg.mp (le_of_tendsto hl ((eventually_ge_atTop s).mono fun _ h => ha h))

end Normal

namespace LatticeModifications

lemma Micro.leafTail_le (m : Micro) (s : ℝ) :
    m.leafTail s ≤ m.tail * exp (-s) := by
  rw [leafTail_eq_normal,tail_eq_leading]
  exact Normal.tail_peak m.peak_pos _

namespace TrimBits
variable (t : TrimBits) (m : Micro) (s : ℝ)

def lot := ∏ l ∈ t.leaves m, m.leafTail (m.fee s l)

def quota := t.rank m * (if t.scan then exp (-s) else 1)

lemma lot_pos : 0 < t.lot m s := by unfold lot; positivity
lemma quota_pos : 0 < t.quota m s := by unfold quota; split <;> positivity

positivity_by lot _ _ _ using lot_pos
positivity_by quota _ _ _ using quota_pos

lemma quota_eq : t.quota m s = ∏ l ∈ t.leaves m, m.tail * exp (-(m.fee s l)) := by
  have E (l : m.Leaf) : exp (-(m.fee s l)) = if l = none then exp (-s) else 1 := by
    cases l <;> simp [Micro.fee]
  simp_rw [E]
  rw [Finset.prod_mul_distrib]
  simp [quota,rank]

lemma lot_le : t.lot m s ≤ t.quota m s := by
  rw [quota_eq]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => m.leafTail_le _

end TrimBits

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
open ProbabilityTheory

namespace Vox

/-- Early consequences used to build the capsule. -/
structure RankLaw (D : Vox R p C) : Prop where
  weave : D.weave.Factorizes fun x => rk x
  score {A} (x : RayBeam (EN.State D.geo A)) :
    (D.score x).IsLaw (gaussianReal 0 x.variance.toNNReal)

namespace RankLaw

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
variable {m : Micro} {l : m.Leaf} {D : Vox R p C} (hD : D.RankLaw) (x : Chip)
include hD

lemma rk_leaf (S : h.Songs p m l) (q : ℝ) (hv : (D.vibe S).Taut x) :
    rk (D.leaf x S q) = m.leafTail q := by
  rw [D.leaf_eq x hv]
  have eq := (hD.score ((D.vibe S).voltage x)).2 (m.peak^2+q)
  rw [hv.voltage] at eq
  exact eq.symm

lemma leaf_le (S : h.Songs p m l) (q : ℝ) :
    rk (D.leaf x S q) ≤ m.leafTail q := by
  by_cases hv : (D.vibe S).Taut x
  · exact (hD.rk_leaf x S q hv).le
  · rw [leaf, ite_eq_right hv, Sb.rk_bot]
    positivity

variable (t : TrimBits) (S : ∀ l, h.Songs p m l) (s : ℝ)

lemma chip_prod :
    rk (D.chip x t S s) = ∏ l ∈ t.leaves m, rk (D.leaf x (S l) (m.fee s l)) := by
  unfold chip Weaver.tuck
  refine (hD.weave.weave _ _).trans ?_
  exact Finset.prod_attach _ (fun l => rk (D.leaf x (S l) (m.fee s l)))

lemma rk_chip (hv : ∀ l ∈ t.leaves m, (D.vibe (S l)).Taut x) :
    rk (D.chip x t S s) = t.lot m s := by
  rw [hD.chip_prod]
  exact Finset.prod_congr rfl fun l hl => hD.rk_leaf _ _ _ (hv l hl)

lemma chip_le :
    rk (D.chip x t S s) ≤ t.lot m s := by
  rw [hD.chip_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => rk_nonneg _) fun _ _ => hD.leaf_le ..

end RankLaw
end Vox

namespace Station

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*}
variable (r : Station I l y) (P : Reserve) (A : Badges) (i : I)

def lot :=
  ∏ b : A, (P.bits b).lot (r.micro i b) ((r.s i).score b)

section
omit [GenericKit]

lemma lot_pos : 0 < r.lot P A i := by unfold lot; positivity

positivity_by lot _ _ _ _ using lot_pos

def quota :=
  ∏ b : A, (P.bits b).quota (r.micro i b) ((r.s i).score b)

lemma lot_le : r.lot P A i ≤ r.quota P A i :=
  Finset.prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => TrimBits.lot_le ..

lemma quota_eq :
    r.quota P A i = P.mass A (r.micro i) * (r.s i).weight A := by
  simp only [quota,TrimBits.quota,Reserve.bits,ite_true]
  rw [Finset.prod_mul_distrib,← exp_sum,Finset.sum_neg_distrib,
    Finset.sum_coe_sort]
  exact congrArg₂ (· * ·) (Finset.prod_attach A (fun b => (P.bits b).rank (r.micro i b))) rfl

end

variable {D : Vox R p C} (hD : D.RankLaw) (X : r.poses A i)

def Loud (r : Station I l y) (D : Vox R p C) (P : Reserve) (A : Badges) (i : I)
    (X : r.poses A i) : Prop :=
  ∀ t, (D.vibe (r.route P A i X t)).Taut (r.x t.1)

include hD

lemma cut_prod :
    rk (r.cut D P A i X) = ∏ b : A,
      rk (D.chip (r.x b) (P.bits b) (r.joints A i X b) ((r.s i).score b)) :=
  (congrArg rk (r.cut_chip P A i D X)).trans (hD.weave.weave _ _)

lemma rk_cut (hv : r.Loud D P A i X) :
    rk (r.cut D P A i X) = r.lot P A i := by
  rw [r.cut_prod P A i hD X]
  exact Finset.prod_congr rfl fun b _ => hD.rk_chip _ _ _ _ (fun l hl => hv ⟨b,l,hl⟩)

lemma cut_le :
    rk (r.cut D P A i X) ≤ r.lot P A i := by
  rw [r.cut_prod P A i hD X]
  exact Finset.prod_le_prod₀ (fun _ _ => rk_nonneg _) fun _ _ => hD.chip_le ..

end Station

end LatticeModifications

end OAI.NumberTheory.Langlands
