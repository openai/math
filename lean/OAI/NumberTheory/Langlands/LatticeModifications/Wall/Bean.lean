module

public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.MaxTie
import Mathlib.Tactic.Linarith

/-!
# The forest input for price arrays on walls

Paper 4 `force:ties`, preparatory numerical file.
We use a fixed resolution, fixed primitive vertical prices per stratum,
and allow arbitrary (even recomputed at each site) convex mixing of them.
Output: the Forest.Test hypotheses, plus guard witnesses (used when
certifying a primitive on walls). Inspections with extra coordinates for
proximal pricing will enter later; they have **no** role in the tie count.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open Insertion

structure Bean (Z B I : Type*) where
  /-- nodes of the auxiliary forest -/
  count : ℕ
  F : Forest I (Fin count)
  /-- primitive prices -/
  x : Z → B → I → ℝ
  /-- proximity to the node's closed locus; higher means closer -/
  reach : Z → Fin count → ℝ
  /-- fixed comparison factor -/
  K : ℝ

namespace Bean

variable {Z B I V : Type*} (w : Bean Z B I)

abbrev Node := Fin w.count

structure Law [LT I] : Prop where
  big : 1 ≤ w.K
  values (z b i) : 0 ≤ w.x z b i
  comparable (z b c i) : w.x z b i ≤ w.K * w.x z c i
  unit (z) : ∃ i, ∀ b, w.x z b i = 0
  start (z) : ∃ n, w.F.dim n ≤ w.F.r ∧ 1 ≤ w.K * w.reach z n
  skip (z b n i) : i < w.F.idx n → w.reach z n ≤ w.K * w.x z b i

  step (z b n) {d : ℝ} : 0 < d → d ≤ w.reach z n → d ≤ w.x z b (w.F.idx n) →
    ∃ m, w.F.idx n < w.F.idx m ∧ w.F.dim m < w.F.dim n ∧ d ≤ w.K * w.reach z m

/-- When this holds, the primitive pays its horizontal class,
even with either sign, on specializations from the reading site.
See the geometric implementation. -/
def Guard (z : Z) (b : B) (i : I) : Prop :=
  ∃ n, w.F.idx n = i ∧ w.K * w.x z b i < w.reach z n

/-- Readiness for a given precision parameter P fixed before
choosing index spacings and wallet normalization u. -/
def ready (T : V → I → ℝ) (P u : ℝ) (z : Z) (n : w.Node) (i : I) : Prop :=
  ∀ v, P * T v i * u ≤ w.reach z n

/-- Trial conditions for the tie test and guarding. -/
structure Trial [LT I] (T : V → I → ℝ) (ε P u : ℝ) : Prop where
  hier : Hierarchy T ε w.K
  money : 0 < u
  precision : w.K ^ 2 < P
  shallow (v i) : w.K * (P * T v i * u) ≤ 1
  cross (v v' i j) : i < j → 2 * w.K * P * T v' j ≤ T v i

/-- Vertex price, in wallet units, lies between primitive offers
(no prescribed convex coefficients needed). -/
def Between (z : Z) (u : ℝ) (y : V → I → ℝ) : Prop :=
  ∀ v i, ∃ b c, w.x z b i ≤ y v i * u ∧ y v i * u ≤ w.x z c i

variable {w} {P u ε : ℝ} {z : Z} {T y : V → I → ℝ}

section
variable [LT I]

lemma Trial.K_pos (h : w.Trial T ε P u) : 0 < w.K :=
  zero_lt_one.trans_le h.hier.K_one

lemma Trial.prec (h : w.Trial T ε P u) : w.K < P := by
  refine lt_of_le_of_lt ?_ h.precision
  rw [sq]
  exact le_mul_of_one_le_left h.K_pos.le h.hier.K_one

lemma Law.last (hw : w.Law) (z) (b : B) {n}
    (hr : 0 < w.reach z n) (hl : w.F.dim n = 0) :
    w.x z b (w.F.idx n) = 0 := by
  by_contra ne
  obtain ⟨m,_,lt,_⟩ := hw.step z b n
    (lt_min hr ((hw.values ..).lt_of_ne (Ne.symm ne))) (min_le_left ..) (min_le_right ..)
  omega

lemma Law.x_le (hw : w.Law) (hy : w.Between z u y) (b : B) (v : V) (i : I) :
    w.x z b i ≤ w.K * (y v i * u) := by
  obtain ⟨c,_,hc,_⟩ := hy v i
  exact (hw.comparable z b c i).trans
    (mul_le_mul_of_nonneg_left hc (zero_le_one.trans hw.big))

lemma Law.y_nonneg (hw : w.Law) (hy : w.Between z u y)
    (hu : 0 < u) (v : V) (i : I) : 0 ≤ y v i := by
  obtain ⟨_,_,lo,_⟩ := hy v i
  exact nonneg_of_mul_nonneg_left ((hw.values ..).trans lo) hu

lemma Law.y_zero (hw : w.Law) (hy : w.Between z u y)
    (hu : 0 < u) {i} (hx : ∀ b, w.x z b i = 0) (v) : y v i = 0 := by
  obtain ⟨_,_,_,up⟩ := hy v i
  rw [hx] at up
  exact le_antisymm (nonpos_of_mul_nonpos_left up hu) (hw.y_nonneg hy hu v i)

lemma Law.test (hw : w.Law) (h : w.Trial T ε P u) (hy : w.Between z u y) :
    w.F.Test T ε w.K y (w.ready T P u z) where
  hier := h.hier
  values := hw.y_nonneg hy h.money
  unit v := by
    obtain ⟨i,hi⟩ := hw.unit z
    exact ⟨i,hw.y_zero hy h.money hi v⟩
  start := by
    obtain ⟨n,hd,hr⟩ := hw.start z
    exact ⟨n,hd,fun i v => le_of_mul_le_mul_left ((h.shallow v i).trans hr) h.K_pos⟩
  skip {n i} a hi v := by
    obtain ⟨b,_,lo,_⟩ := hy v i
    have lt : w.K * (T v i * u) < P * T v i * u := by
      simpa only [mul_assoc] using
        (mul_lt_mul_of_pos_right h.prec (mul_pos (h.hier.pos v i) h.money))
    refine (mul_lt_mul_iff_of_pos_right h.money).mp
      ((mul_lt_mul_iff_of_pos_left h.K_pos).mp ?_)
    exact lt.trans_le (((a v).trans (hw.skip z b n i hi)).trans
      (mul_le_mul_of_nonneg_left lo h.K_pos.le))
  compare {n} _ {v} _ v' := by
    obtain ⟨_,_,_,up⟩ := hy v' (w.F.idx n)
    refine le_of_mul_le_mul_right ?_ h.money
    rw [mul_assoc]
    exact up.trans (hw.x_le hy _ v _)
  last {n} a hl v :=
    hw.y_zero hy h.money (fun b => hw.last z b
      ((mul_pos (mul_pos (h.K_pos.trans h.prec) (h.hier.pos ..)) h.money).trans_le (a v)) hl) v
  child {n} a {v} hv := by
    have pos := h.hier.pos v (w.F.idx n)
    have cut : T v (w.F.idx n) / 2 ≤ P * T v (w.F.idx n) :=
      (half_lt_self pos).le.trans
        (le_mul_of_one_le_left pos.le (h.hier.K_one.trans h.prec.le))
    obtain ⟨_,b,_,up⟩ := hy v (w.F.idx n)
    obtain ⟨m,hi,hd,hr⟩ := hw.step z b n (mul_pos (half_pos pos) h.money)
      ((mul_le_mul_of_nonneg_right cut h.money.le).trans (a v))
      ((mul_le_mul_of_nonneg_right hv h.money.le).trans up)
    refine ⟨m,hi,hd,fun i hi' v' => le_of_mul_le_mul_left (le_trans ?_ hr) h.K_pos⟩
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ h.money.le
    refine (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mpr ?_
    simpa only [mul_assoc] using h.cross v v' _ _ hi'

end

section
variable [LinearOrder I] [Fintype I] [Fintype V]

lemma Law.ready_of_near (hw : w.Law) (h : w.Trial T ε P u) (hy : w.Between z u y)
    {v i} (hi : (v,i) ∈ Forest.near T y ε) :
    ∃ n, w.F.idx n = i ∧ w.ready T P u z n i := by
  have test := hw.test h hy
  suffices ∀ d : ℕ, ∀ n : w.Node, w.F.dim n ≤ d →
      w.ready T P u z n i → w.ready T P u z n (w.F.idx n) →
      ∃ m, w.F.idx m = i ∧ w.ready T P u z m i by
    obtain ⟨n,hd,hn⟩ := test.start
    exact this _ n hd (hn _) (hn _)
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro n hd hn hr
    rcases (test.idx_le_of_near hi hn).eq_or_lt with e|l
    · exact ⟨n,e,hn⟩
    obtain ⟨m,hi',ld,hm⟩ := test.child hr (test.before_high hi l)
    exact ih _ (ld.trans_le hd) m le_rfl (hm _ l) (hm _ hi')

lemma Law.guard (hw : w.Law) (h : w.Trial T ε P u) (hy : w.Between z u y)
    {v i} (hi : (v,i) ∈ Forest.near T y ε) (b : B) :
    w.Guard z b i := by
  obtain ⟨n,e,hn⟩ := hw.ready_of_near h hy hi
  refine ⟨n,e,lt_of_lt_of_le ?_ (hn v)⟩
  calc
    _ ≤ w.K * (w.K * (y v i * u)) := mul_le_mul_of_nonneg_left (hw.x_le hy _ v _) h.K_pos.le
    _ ≤ w.K ^ 2 * T v i * u := by
      rw [← mul_assoc, ← sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((hw.test h hy).near_low hi).le (sq_nonneg _))
        h.money.le
    _ < P * T v i * u :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h.precision (h.hier.pos ..)) h.money

end

end Bean
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
