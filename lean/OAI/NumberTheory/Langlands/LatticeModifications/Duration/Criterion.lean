module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Bounds

/-!
# Leverage the rise bounds

Short-prefix estimates squeeze directly. Conversely if even a *single*
prefix isn't too long, extract small rise in that rectangle,
which forces flexibility separately on each badge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open EN ArithmeticIntersections Arith Filter _root_.Topology

variable {p : Nat.Primes}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
  {r : Station I l y} {A : Badges}
  {U : UFrame I} {W : I → ℝ} {d : I → Badge → ℝ}

lemma total_nonneg {i w} (hw : 0 < w) (hd : ∀ b ∈ A, 0 < d i b) :
    0 ≤ total r A d i w := Finset.sum_nonneg fun b _ =>
  mul_nonneg (by positivity) (amount_bounds hw (hd b b.2)).1

lemma flexible_of_total
    (hw : ∀ᶠ i in U.f, 0 < W i)
    (hd : ∀ᶠ i in U.f, ∀ b ∈ A, 0 < d i b)
    (h : Tendsto (fun i => total r A d i (W i)) U.f (𝓝 0)) :
    Flexible r A U W d := by
  refine ⟨hd,fun b => tendsto_order.mpr ⟨fun ε he => ?_, fun ε he => ?_⟩⟩
  · filter_upwards [hw, hd] with i hw hd
    exact he.trans_le (mul_nonneg (by positivity) (div_nonneg hw.le (hd b b.2).le))
  filter_upwards [hw, hd,
    (tendsto_order.mp h).2 (min 1 ε / 2) (by positivity)] with i hw hd hi
  let N := (Fintype.card (r.micro i b).Leaf : ℝ)
  have hN : 1 ≤ N := by unfold N; exact_mod_cast Fintype.card_pos
  have h₀ : N * amount (W i) (d i b) < min 1 ε / 2 := by
    apply lt_of_le_of_lt _ hi
    exact Finset.single_le_sum (f := fun c : A =>
      Fintype.card (r.micro i c).Leaf * amount (W i) (d i c)) (fun c _ =>
      mul_nonneg (by positivity) (amount_bounds hw (hd c c.2)).1) (Finset.mem_univ b)
  change N * (W i / d i b) < ε
  unfold amount at h₀
  rcases le_total 1 (W i / d i b) with h'|h'
  · rw [min_eq_left h'] at h₀
    linarith [min_le_left 1 ε]
  · rw [min_eq_right h'] at h₀
    linarith [min_le_right 1 ε]

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] {f : Festival B T R}

lemma WeakFlat.active (hwk : WeakFlat f r A U W d) : Active r A U := by
  obtain ⟨n,h⟩ := hwk
  use n
  filter_upwards [h 1 one_pos] with i ⟨x,hx,_⟩
  exact ⟨x,hx⟩

lemma Flat.weak (hw : ∀ᶠ i in U.f, 0 < W i)
    (ha : Active r A U) (h : Flat f r A U W d) :
    WeakFlat f r A U W d := by
  obtain ⟨n,hn⟩ := ha
  refine ⟨n, fun ε he => ?_⟩
  filter_upwards [hw, hn, h n ε he] with i hw ⟨x,hx⟩ flat
  let e : (B.prime p).Eval := Classical.ofNonempty
  refine ⟨x, hx, e, ?_⟩
  linarith [(abs_lt.mp (flat x hx _ hw le_rfl e)).2]

lemma flat_vacuous (ha : ¬ Active r A U) : Flat f r A U W d := by
  intro n ε _
  have h : ∀ᶠ i in U.f, ¬ ∃ X, r.Allows A n i X :=
    Ultrafilter.eventually_not.mpr fun hn => ha ⟨n,hn⟩
  filter_upwards [h] with i hi X hX
  exact (hi ⟨X,hX⟩).elim

namespace FractionEstimate

variable (bnd : FractionEstimate f r A U W d) (hr : r.Valid U A)
include bnd hr

lemma flat (hf : Flexible r A U W d) : Flat f r A U W d := by
  intro n ε he
  filter_upwards [hf.positive, hf.ample, bnd n,
    (tendsto_order.mp (bid_low _ _ hr)).1 (1-ε) (by linarith),
    (tendsto_order.mp (bid_high _ _ hr hf)).2 (1+ε) (by linarith)]
    with i hd ample claim l h X hX w hw hw' e
  obtain ⟨lo,hi⟩ := claim hd X hX w hw e
  have left : 1 - ε < fraction f r A d i X w e := by
    refine l.trans_le (le_trans (le_mul_of_one_le_right
      (div_nonneg (bid_pos ..).le (quota_pos ..).le) ?_) lo)
    exact le_add_of_nonneg_right (div_nonneg (total_nonneg hw hd) (by norm_num))
  rw [abs_lt]
  constructor <;> linarith [(hi hw' ample).trans_lt h]

variable (hw : ∀ᶠ i in U.f, 0 < W i) (hd : ∀ᶠ i in U.f, ∀ b ∈ A, 0 < d i b)
include hw hd

lemma flexible (hwk : WeakFlat f r A U W d) : Flexible r A U W d := by
  obtain ⟨n,hn⟩ := hwk
  refine flexible_of_total hw hd (tendsto_order.mpr ⟨fun ε he => ?_, fun ε he => ?_⟩)
  · filter_upwards [hw, hd] with i wi di
    exact he.trans_le (total_nonneg wi di)
  have pos : 0 < 1 + ε/2 := by positivity
  have lt : (1 + ε/4) / (1 + ε/2) < 1 := (div_lt_iff₀ pos).mpr (by linarith)
  filter_upwards [hw, hd, bnd n, (tendsto_order.mp (bid_low _ _ hr)).1 _ lt,
    hn (ε/4) (by positivity)] with i wi di claim l ⟨X,hX,e,hi⟩
  have lo := (claim di X hX _ wi e).1
  have h := lt_of_mul_lt_mul_left (lo.trans_lt (hi.trans_lt ((div_lt_iff₀ pos).mp l)))
    (div_nonneg (bid_pos ..).le (quota_pos ..).le)
  linarith only [h]

theorem criterion : FlatCriterion f r A U W d where
  flat := by
    constructor
    · exact fun h ha => bnd.flexible hr hw hd (h.weak hw ha)
    · intro h
      by_cases ha : Active r A U
      · exact bnd.flat hr (h ha)
      · exact flat_vacuous ha
  weak := ⟨fun h => ⟨h.active, bnd.flexible hr hw hd h⟩,
    fun h => (bnd.flat hr h.2).weak hw h.1⟩

end FractionEstimate

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
