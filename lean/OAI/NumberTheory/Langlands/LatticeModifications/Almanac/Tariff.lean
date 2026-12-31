module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import OAI.NumberTheory.Langlands.RankedLimit
public import OAI.NumberTheory.Langlands.Subrank.SubrankQuotient
import OAI.NumberTheory.Langlands.UFrame.Diagonal
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-!
# Finite rank part of an ultralimit with no ambient rank bound

A restriction-quotient construction, metric complete by diagonalization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac

open Filter Topology

variable {I : Type*}

structure Tariff (U : UFrame I) (L : I → Type*) [∀ i, Lattice (L i)]
    [∀ i, OrderBot (L i)] [∀ i, Ranked (L i)] where
  fee : I → ℝ
  nonneg : ∀ᶠ i in U.f, 0 ≤ fee i
  base (i) : rk (⊥ : L i) = 0

namespace Tariff

variable {U : UFrame I} {L : I → Type*} [∀ i, Lattice (L i)]
    [∀ i, OrderBot (L i)] [∀ i, Ranked (L i)]
    (T : Tariff U L)
    {x y : ∀ i, L i}

include T in
lemma base_le (i) (a : L i) : 0 ≤ rk a :=
  (T.base i).ge.trans (rk_mono bot_le)

/-- Finite normalized rank. -/
def Paid (x : ∀ i, L i) : Prop :=
  ∃ B : ℝ, ∀ᶠ i in U.f, rk (x i) / T.fee i ≤ B

lemma paid_bot : T.Paid ⊥ :=
  ⟨0, Eventually.of_forall fun i => by simp [T.base]⟩

variable {T}

lemma Paid.sup (hx : T.Paid x) (hy : T.Paid y) : T.Paid (x ⊔ y) := by
  obtain ⟨A,hx⟩ := hx
  obtain ⟨B,hy⟩ := hy
  use A+B
  filter_upwards [T.nonneg,hx,hy] with i hi a b
  refine le_trans ?_ (add_le_add a b)
  rw [← add_div, ← rk_sup_add_rk_inf]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (T.base_le ..)) hi

lemma Paid.of_le (hx : T.Paid x) (he : ∀ᶠ i in U.f, y i ≤ x i) : T.Paid y := by
  obtain ⟨A,hx⟩ := hx
  use A
  filter_upwards [T.nonneg,hx,he] with i hi a e
  exact (div_le_div_of_nonneg_right (rk_mono e) hi).trans a

lemma Paid.of_gap (hx : T.Paid x) {B : ℝ}
    (he : ∀ᶠ i in U.f, gap (y i) (x i) / T.fee i ≤ B) : T.Paid y := by
  obtain ⟨A,hx⟩ := hx
  use A+B
  filter_upwards [T.nonneg,hx,he] with i hi a e
  refine le_trans ?_ (add_le_add a e)
  rw [← add_div, gap_eq, add_sub_cancel]
  exact div_le_div_of_nonneg_right (rk_mono le_sup_left) hi

variable (T)

def Receivables := {x // T.Paid x}

instance : Lattice T.Receivables := Subtype.lattice (fun _ _ => Paid.sup)
  (fun _ _ h _ => h.of_le (Eventually.of_forall fun _ => inf_le_left))

instance : OrderBot T.Receivables := Subtype.orderBot T.paid_bot

private lemma tends (x : T.Receivables) :
    Tendsto (fun i => rk (x.1 i) / T.fee i) U.f
      (𝓝 (limUnder U.f fun i => rk (x.1 i) / T.fee i)) := by
  apply tendsto_nhds_limUnder
  let V := U.ultra.map fun i => rk (x.1 i) / T.fee i
  obtain ⟨B,h⟩ := x.2
  have a : (V : Filter ℝ) ≤ 𝓟 (Set.Icc 0 B) := by
    rw [le_principal_iff]
    exact (T.nonneg.and h).mono fun i a => ⟨div_nonneg (T.base_le ..) a.1, a.2⟩
  obtain ⟨l,-,hl⟩ := isCompact_Icc.ultrafilter_le_nhds V a
  exact ⟨l,hl⟩

def bill : Subrank T.Receivables where
  toFun x := limUnder U.f fun i => rk (x.1 i) / T.fee i
  mono := by
    intro x y h
    refine le_of_tendsto_of_tendsto (tends T x) (tends T y)
      (T.nonneg.mono fun i hi => div_le_div_of_nonneg_right (rk_mono (h i)) hi)
  mod x y := by
    refine tendsto_nhds_unique ((tends T (x ⊔ y)).add (tends T (x ⊓ y))) ?_
    refine ((tends T x).add (tends T y)).congr fun i => ?_
    rw [← add_div, ← add_div, ← rk_sup_add_rk_inf]
    rfl

/-- The space of finite normalized rank cuts. -/
def Space := T.bill.Space

instance : Lattice T.Space := inferInstanceAs (Lattice T.bill.Space)
instance : Ranked T.Space := inferInstanceAs (Ranked T.bill.Space)
instance : OrderBot T.Space := inferInstanceAs (OrderBot T.bill.Space)
instance : MetricSpace T.Space := Ranked.metricSpace _
instance : RankMetric T.Space := ⟨fun _ _ => rfl⟩

open Classical in
def val (x : ∀ i, L i) : T.Space :=
  if h : T.Paid x then T.bill.proj ⟨x,h⟩ else ⊥

def Tracks (x : ∀ i, L i) (k : T.Space) : Prop :=
  T.Paid x ∧ T.val x = k

def rep (k : T.Space) : ∀ i, L i :=
  (Subrank.Space.out (r:=T.bill) k).1

variable {T} {k l : T.Space}

private lemma projects (hx : T.Paid x) : T.Tracks x k ↔ T.bill.proj ⟨x,hx⟩ = k := by
  erw [Tracks, and_iff_right hx, val, dite_eq_left hx]
  rfl

lemma Paid.tracks (hx : T.Paid x) : T.Tracks x (T.val x) := ⟨hx,rfl⟩

lemma tracks_rep (T : Tariff U L) (k : T.Space) : T.Tracks (T.rep k) k :=
  (projects (Subrank.Space.out (r:=T.bill) k).2).mpr (Subrank.Space.proj_out _)

lemma tracks_bot (T : Tariff U L) : T.Tracks ⊥ ⊥ :=
  (projects T.paid_bot).mpr rfl

namespace Tracks

lemma sup (hx : T.Tracks x k) (hy : T.Tracks y l) :
    T.Tracks (x ⊔ y) (k ⊔ l) :=
  (projects (hx.1.sup hy.1)).mpr (congrArg₂ (· ⊔ ·)
    ((projects hx.1).mp hx) ((projects hy.1).mp hy))

lemma inf (hx : T.Tracks x k) (hy : T.Tracks y l) :
    T.Tracks (x ⊓ y) (k ⊓ l) :=
  (projects (hx.1.of_le (Eventually.of_forall fun _ => inf_le_left))).mpr
    (congrArg₂ (· ⊓ ·) ((projects hx.1).mp hx) ((projects hy.1).mp hy))

lemma finset_sup {A : Type*} {p : A → ∀ i, L i} {q : A → T.Space} {s : Finset A}
    (h : ∀ a ∈ s, T.Tracks (p a) (q a)) :
    T.Tracks (fun i => s.sup fun a => p a i) (s.sup q) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sup_empty]; exact tracks_bot T
  | @insert a s _ ih =>
    simp only [Finset.sup_insert]
    exact (h _ (Finset.mem_insert_self ..)).sup
      (ih fun b hb => h _ (Finset.mem_insert_of_mem hb))

lemma tendsto_rk (hx : T.Tracks x k) :
    Tendsto (fun i => rk (x i) / T.fee i) U.f (𝓝 (rk k)) := by
  rw [← (projects hx.1).mp hx]
  exact tends T ⟨x,hx.1⟩

lemma tendsto_gap (hx : T.Tracks x k) (hy : T.Tracks y l) :
    Tendsto (fun i => gap (x i) (y i) / T.fee i) U.f (𝓝 (gap k l)) :=
  (hx.tendsto_rk.sub (hx.inf hy).tendsto_rk).congr fun _ => (sub_div ..).symm

lemma tendsto_dist (hx : T.Tracks x k) (hy : T.Tracks y l) :
    Tendsto (fun i => rdist (x i) (y i) / T.fee i) U.f (𝓝 (dist k l)) :=
  ((hx.tendsto_gap hy).add (hy.tendsto_gap hx)).congr fun _ => (add_div ..).symm

lemma le_iff (hx : T.Tracks x k) (hy : T.Tracks y l) :
    k ≤ l ↔ Tendsto (fun i => gap (x i) (y i) / T.fee i) U.f (𝓝 0) := by
  rw [← gap_eq_zero]
  exact ⟨fun h => h ▸ hx.tendsto_gap hy, tendsto_nhds_unique (hx.tendsto_gap hy)⟩

lemma eq_iff (hx : T.Tracks x k) (hy : T.Tracks y l) :
    k = l ↔ Tendsto (fun i => rdist (x i) (y i) / T.fee i) U.f (𝓝 0) := by
  rw [← dist_eq_zero]
  exact ⟨fun h => h ▸ hx.tendsto_dist hy, tendsto_nhds_unique (hx.tendsto_dist hy)⟩

lemma mono (hx : T.Tracks x k) (hy : T.Tracks y l) (e : ∀ᶠ i in U.f, x i ≤ y i) : k ≤ l :=
  (hx.le_iff hy).mpr (tendsto_const_nhds.congr' (e.mono fun i h => by
    dsimp; rw [gap_eq_zero.mpr h, zero_div]))

lemma congr (hx : T.Tracks x k) (e : ∀ᶠ i in U.f, x i = y i) : T.Tracks y k :=
  have g := (hx.1.of_le (e.mono fun _ h => h.ge)).tracks
  ⟨g.1, le_antisymm (g.mono hx (e.mono fun _ h => h.ge))
    (hx.mono g (e.mono fun _ h => h.le))⟩

end Tracks

variable (T)

lemma space_base : rk (⊥ : T.Space) = 0 :=
  tendsto_nhds_unique T.tracks_bot.tendsto_rk
    (tendsto_const_nhds.congr fun _ => by simp [T.base])

/-- Internal condition on representatives, modulo choice of representative. -/
def In (P : ∀ i, L i → Prop) : Set T.Space :=
  {k | ∃ x, T.Tracks x k ∧ ∀ᶠ i in U.f, P i (x i)}

variable [U.CI]

private lemma diagonal {P : ∀ i, L i → Prop} {K : ℕ → T.Space}
    (h : ∀ n, K n ∈ T.In P) (c : CauchySeq K) :
    ∃ k ∈ T.In P, Tendsto K atTop (𝓝 k) := by
  choose x hx hp using h
  obtain ⟨b,-,hb,h0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose N hN using fun r => Metric.cauchySeq_iff.mp c (b r) (hb r)
  obtain ⟨f,hf⟩ := U.diagonal_countable (atTop : Filter ℕ)
    (fun r n i => P i (x n i) ∧ rdist (x n i) (x (N r) i) / T.fee i ≤ b r)
    (fun r => (eventually_ge_atTop (N r)).mono fun n hn =>
      (hp n).and (((hx n).tendsto_dist (hx (N r))).eventually
        (ge_mem_nhds (hN r n hn _ le_rfl))))
  let y := fun i => x (f i) i
  have hy : T.Paid y := (hx (N 0)).1.of_gap (B:=b 0) (by
    filter_upwards [hf 0,T.nonneg] with i a e
    exact (div_le_div_of_nonneg_right (gap_le_rdist ..) e).trans a.2)
  refine ⟨T.val y, ⟨y,hy.tracks,(hf 0).mono fun _ a => a.1⟩, Metric.tendsto_atTop.mpr ?_⟩
  intro ε he
  obtain ⟨r,hr⟩ := (h0.eventually (gt_mem_nhds (half_pos he))).exists
  change b r < _ at hr
  refine ⟨N r, fun n hn => ?_⟩
  have g := le_of_tendsto (hy.tracks.tendsto_dist (hx (N r))) ((hf r).mono fun _ a => a.2)
  rw [dist_comm] at g
  exact (dist_triangle _ (K (N r)) _).trans_lt
    ((add_lt_add_of_lt_of_le (hN r n hn _ le_rfl) g).trans (by linarith))

instance : CompleteSpace T.Space := by
  refine Metric.complete_of_cauchySeq_tendsto fun K c => ?_
  obtain ⟨k,-,e⟩ := T.diagonal (P:=fun _ _ => True)
    (fun _ => ⟨_,tracks_rep T _, eventually_true _⟩) c
  exact ⟨k,e⟩

lemma closed_in (P : ∀ i, L i → Prop) : IsClosed (T.In P) := by
  refine IsSeqClosed.isClosed fun K x h e => ?_
  obtain ⟨k,hk,hg⟩ := T.diagonal h e.cauchySeq
  exact tendsto_nhds_unique hg e ▸ hk

end Tariff
end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
