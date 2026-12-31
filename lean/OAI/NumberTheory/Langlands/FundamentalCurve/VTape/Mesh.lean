module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Mask

/-! Discrete payouts, and comparison of pressure to discretely sampled penalties. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections
open scoped Ac NNReal

variable {R : Arith} [Arith.Compatible R]

structure Mesh (R : Arith) where
  aux : R.Bundle
  cell : ℕ → aux.Cut

namespace Mesh

variable (g : Mesh R) (n : ℕ) (l : ℝ≥0)
variable (B : R.Bundle)

/-- Lift a cut, constrained on the mesh cells. -/
def lift (X : B.Cut) (C : ℕ → B.Cut) : (B.tensor g.aux).Cut :=
  (tRight _).sub X ⊓ ((Finset.range n).inf fun i => (C i).boxPlus (g.cell i))

/-- Discrete penalties. -/
def fees (C : ℕ → B.Cut) : CutTilt B.Cut :=
  (List.range n).reverse.map fun i => (l, C i)

omit [Arith.Compatible R] in
lemma fees_charge (C : ℕ → B.Cut) (U : B.Cut) :
    (fees n l B C).charge U = ∑ i ∈ Finset.range n, (l : ℝ) * gap U (C i) := by
  induction n with
  | zero => simp [fees]
  | succ n ih =>
    have he : fees (n+1) l B C = (l, C n) :: fees n l B C := by
      simp [fees, List.range_succ]
    rw [he, CutTilt.charge_cons, ih, Finset.sum_range_succ, add_comm]

def pot (X : B.Cut) (J : CutTilt B.Cut) (u : ℝ) : ℝ :=
  (B.degree + J.charges).capacity X u

@[simp] lemma pot_nil (X : B.Cut) (u : ℝ) :
    pot B X [] u = B.degree.capacity X u := by
  simp [pot]

lemma reward (J : CutTilt B.Cut) (U : B.Cut) (u : ℝ) :
    (B.degree + J.charges).reward u U = B.degree.reward u U + ↑(-J.charge U) := by
  rw [Degree.reward, Degree.reward, Degree.add_apply, CutTilt.charges_apply, add_right_comm]

lemma pot_sub_le (X : B.Cut) (u : ℝ) {J K : CutTilt B.Cut} {e : ℝ}
    (h : ∀ U, K.charge U - J.charge U ≤ e) :
    pot B X J u - pot B X K u ≤ e := by
  rw [sub_le_iff_le_add', pot, pot]
  apply Degree.capacity_le
  intro U hU
  rw [EReal.coe_add]
  apply le_trans _ (add_le_add ((B.degree + K.charges).reward_le_capacity u hU) (le_refl _))
  rw [reward, reward, add_assoc, ← EReal.coe_add]
  exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (by linarith [h U]))

lemma abs_pot_sub_le (X : B.Cut) (u : ℝ) {J K : CutTilt B.Cut} {e : ℝ}
    (h : ∀ U, |J.charge U - K.charge U| ≤ e) :
    |pot B X J u - pot B X K u| ≤ e :=
  abs_sub_le_iff.mpr
    ⟨pot_sub_le _ _ _ fun U => (abs_sub_le_iff.mp (h U)).2,
     pot_sub_le _ _ _ fun U => (abs_sub_le_iff.mp (h U)).1⟩

/-- Target paid at a point. -/
def atPoint (I : List (MaskJob B)) (x : ℝ) : B.Cut :=
  ⨅ p ∈ I, ⨅ _ : x ∈ Set.Ioc p.lo p.hi, p.target

variable {B} {I : List (MaskJob B)} {w : ℝ} (hI : MaskJob.ValidList I w)
variable {p : MaskJob B} {x : ℝ}

lemma atPoint_top (h : ∀ p ∈ I, x ∉ Set.Ioc p.lo p.hi) :
    atPoint B I x = ⊤ :=
  top_unique (le_iInf fun p => le_iInf fun hp => le_iInf fun hx => (h p hp hx).elim)

include hI in
lemma atPoint_eq (hp : p ∈ I) (hx : x ∈ Set.Ioc p.lo p.hi) :
    atPoint B I x = p.target := by
  unfold atPoint
  apply le_antisymm (iInf_le_of_le p (iInf_le_of_le hp (iInf_le _ hx)))
  refine le_iInf fun q => le_iInf fun hq => le_iInf fun hy => ?_
  by_cases he : p = q
  · exact le_of_eq (congrArg _ he)
  · exfalso
    let : Std.Symm (fun p q : MaskJob B => Disjoint (Set.Ioc p.lo p.hi) (Set.Ioc q.lo q.hi)) :=
      ⟨fun _ _ hd => hd.symm⟩
    exact Set.disjoint_left.mp (hI.2.forall hp hq he) hx hy

lemma gap_atPoint_cons (p : MaskJob B) (h : MaskJob.ValidList (p::I) w)
    (U : B.Cut) (x : ℝ) :
    gap U (atPoint B (p::I) x) =
      (if x ∈ Set.Ioc p.lo p.hi then gap U p.target else 0) + gap U (atPoint B I x) := by
  split
  next hx =>
    rw [atPoint_eq h (by simp) hx,
      atPoint_top (fun q hq => Set.disjoint_left.mp ((List.pairwise_cons.mp h.2).1 q hq) hx)]
    simp [gap]
  next hx =>
    have he : atPoint B (p::I) x = atPoint B I x := by
      simp [atPoint, iInf_or, iInf_inf_eq, hx, -Set.mem_Ioc]
    rw [he, zero_add]

def points (i : ℕ) : ℝ := (i+1 : ℝ) * l

def sampled (I : List (MaskJob B)) (i : ℕ) : B.Cut := atPoint B I (points l i)

def hits (a b : ℝ) : Finset ℕ :=
  Finset.filter (fun i => points l i ∈ Set.Ioc a b) (Finset.range n)

variable (hl : 0 < (l : ℝ)) (hn : n = ⌊w / (l : ℝ)⌋₊)
include hl hn

lemma hits_error {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ w) :
    |(hits n l a b).card * (l : ℝ) - (b - a)| ≤ l := by
  let count (x : ℝ) := ⌊x / (l : ℝ)⌋₊
  have hc : Monotone count := fun _ _ h =>
    Nat.floor_mono (div_le_div_of_nonneg_right h hl.le)
  have hp (i : ℕ) (x : ℝ) (hx : 0 ≤ x) : i < count x ↔ points l i ≤ x := by
    dsimp [count]
    rw [← Nat.succ_le_iff, Nat.le_floor_iff (div_nonneg hx hl.le), le_div_iff₀ hl,
      Nat.cast_succ, points]
  have he : hits n l a b = Finset.Ico (count a) (count b) := by
    ext i
    rw [hits, Finset.mem_filter, Finset.mem_range, Set.mem_Ioc, ← hp _ b (ha.trans hab),
      ← not_le (a := points l i), ← hp _ a ha, not_lt, Finset.mem_Ico]
    exact and_iff_right_of_imp fun hh => hh.2.trans_le (hn.symm ▸ hc hb)
  rw [he, Nat.card_Ico, Nat.cast_sub (hc hab)]
  have hlow (x : ℝ) (hx : 0 ≤ x) : count x * (l : ℝ) ≤ x :=
    (le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg hx hl.le))
  have hupp (x : ℝ) : x < (count x + 1 : ℝ) * l :=
    (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one _)
  rw [abs_le]
  constructor <;> linarith [hlow a ha, hlow b (ha.trans hab), hupp a, hupp b]

include hI in
lemma charge_error (U : B.Cut) :
    |(fees n l B (sampled l I)).charge U - (MaskJob.fees I).charge U| ≤
      I.length * l * B.rank := by
  rw [fees_charge]
  induction I with
  | nil => simp [sampled, atPoint, gap, MaskJob.fees]
  | cons p I ih =>
    obtain ⟨ha, hab, hb, _⟩ := hI.1 p List.mem_cons_self
    specialize ih ⟨(fun q hq => hI.1 q (List.mem_cons_of_mem p hq)),
      (List.pairwise_cons.mp hI.2).2⟩
    have hf : MaskJob.fees (p :: I) =
        ((p.hi - p.lo).toNNReal, p.target) :: MaskJob.fees I := rfl
    rw [hf, CutTilt.charge_cons, Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
    simp only [sampled, gap_atPoint_cons p hI, mul_add, Finset.sum_add_distrib,
      mul_ite, mul_zero, ← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, add_sub_add_comm,
      ← sub_mul, List.length_cons, Nat.cast_add, Nat.cast_one]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_of_nonneg (gap_nonneg ..), add_mul, add_mul, one_mul]
    rw [add_comm]
    apply add_le_add ih
    refine mul_le_mul (hits_error n l hl hn ha hab hb) ?_ (gap_nonneg ..) hl.le
    exact (sub_le_self _ (rk_nonneg (U ⊓ p.target))).trans
      ((rk_mono (show U ≤ ⊤ from le_top)).trans (Sb.rk_top _).le)

include hI in
lemma pressure_error (X : B.Cut) :
    |pot B X (fees n l B (sampled l I)) w - MaskJob.pressure I X w| ≤
      I.length * l * B.rank :=
  abs_pot_sub_le _ _ _ (charge_error n l hI hl hn)

omit hl hn
variable {G : Type} [TopologicalSpace G] [MeasurableSpace G]

abbrev mask (t : VTape R G) (w : ℝ) : Mask t w where
  aux := g.aux
  seed a b := (hits n l a b).inf g.cell

variable (t : VTape R G)

include hI in
lemma lift_eq (X : B.Cut) :
    g.lift n B X (sampled l I) = (g.mask n l t w).input B X I := by
  simp only [lift, Mask.input, mask, Sb.boxPlus_finset_inf]
  congr 1
  apply le_antisymm
  · refine le_iInf fun p => le_iInf fun hp => Finset.le_inf fun i hi => ?_
    obtain ⟨hi, hx⟩ := Finset.mem_filter.mp hi
    apply (Finset.inf_le hi).trans
    rw [sampled, atPoint_eq hI hp hx]
  refine Finset.le_inf fun i hi => ?_
  by_cases hx : ∃ p ∈ I, points l i ∈ Set.Ioc p.lo p.hi
  · obtain ⟨p,hp,hx⟩ := hx
    refine iInf_le_of_le p (iInf_le_of_le hp ?_)
    rw [sampled, atPoint_eq hI hp hx]
    exact Finset.inf_le (Finset.mem_filter.mpr ⟨hi,hx⟩)
  · push Not at hx
    rw [sampled, atPoint_top hx, Sb.top_boxPlus]
    exact le_top

omit [Arith.Compatible R] in
lemma seed_self (a : ℝ) : (g.mask n l t w).seed a a = ⊤ := by simp [mask,hits]

omit [Arith.Compatible R] in
lemma seed_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (g.mask n l t w).seed a b ⊓ (g.mask n l t w).seed b c =
      (g.mask n l t w).seed a c := by
  have he : hits n l a b ∪ hits n l b c = hits n l a c := by
    ext
    rw [Finset.mem_union, hits, hits, hits, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_filter, ← and_or_left, ← Set.mem_union, Set.Ioc_union_Ioc_eq_Ioc hab hbc]
  simp only [mask, ← he, Finset.inf_union]

include hI in
lemma clear_sampled (hb : B.Clear ⊤) (i : ℕ) : B.Clear (sampled l I i) := by
  by_cases hx : ∃ p ∈ I, points l i ∈ Set.Ioc p.lo p.hi
  · obtain ⟨p,hp,hx⟩ := hx
    rw [sampled, atPoint_eq hI hp hx]
    exact (hI.1 _ hp).2.2.2
  · push Not at hx
    rwa [sampled, atPoint_top hx]

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Mesh
