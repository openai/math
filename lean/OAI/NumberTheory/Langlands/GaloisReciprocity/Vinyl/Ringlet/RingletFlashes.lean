module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Ringlet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.MeasureTheory.Langlands.FiniteHaarProbability
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular
import OAI.NumberTheory.Langlands.Horizon
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.OpenBar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# The phase on the original tape

## Singleton tests after specialization
-/

noncomputable section

open OAI.MeasureTheory.Langlands

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Ringlet
open ArithmeticIntersections Arith _root_.Filter _root_.MeasureTheory Set
open scoped _root_.Topology

open Ranked

variable {Λ : Type} [Lattice Λ]

theorem gap_two (r : Subrank Λ) {x y a b} (h : r.gap x a ≤ 0) (k : r.gap y b ≤ 0) :
    r.gap (x ⊔ y) (a ⊔ b) ≤ 0 ∧ r.gap (x ⊓ y) (a ⊓ b) ≤ 0 := by
  have := r.gap_sup_inf x a y b
  constructor
  · linarith [r.gap_nonneg (x ⊓ y) (a ⊓ b)]
  · linarith [r.gap_nonneg (x ⊔ y) (a ⊔ b)]

variable [BoundedOrder Λ] [Ranked Λ]

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]

/-- A finite dial determined on singletons. -/
structure Lens (X : Set G → Λ) : Prop where
  bot : rk (⊥ : Λ) = 0
  mono : Monotone X
  span (x : G) : X {x} ⊔ X {x}ᶜ = ⊤
  rank (s) : rk (X s) = rk (⊤ : Λ) * (haarProb G).real s

namespace Lens
variable {X : Set G → Λ} (h : Lens X)
include h

theorem full : X univ = ⊤ := eq_of_le_of_rk_ge le_top (by simp [h.rank])

theorem empty : X ∅ = ⊥ :=
  (eq_of_le_of_rk_ge bot_le (by simp [h.rank, h.bot])).symm

theorem top (y : G) {s} (i : y ∉ s) : X sᶜ ⊔ X {y}ᶜ = ⊤ :=
  top_unique ((h.span y).ge.trans (sup_le_sup_right (h.mono (singleton_subset_iff.mpr i)) _))

theorem add {s t} (d : Disjoint s t) : rk (X (s ∪ t)) = rk (X s) + rk (X t) := by
  rw [h.rank, h.rank, h.rank, measureReal_union d t.toFinite.measurableSet, mul_add]

theorem cut (y : G) {s} (i : y ∉ s) : X (insert y s)ᶜ = X sᶜ ⊓ X {y}ᶜ := by
  refine eq_of_le_of_rk_ge (le_inf
    (h.mono (compl_subset_compl.mpr (subset_insert ..)))
    (h.mono (compl_subset_compl.mpr (singleton_subset_iff.mpr (mem_insert ..))))) ?_
  have a := h.add (disjoint_compl_right (a := ({y} : Set G)))
  rw [union_compl_self, h.full] at a
  have b := h.add (show Disjoint ({y} : Set G) (insert y s)ᶜ by simp)
  rw [show {y} ∪ (insert y s)ᶜ = sᶜ by
    ext z; by_cases hz : z = y <;> simp [hz, i]] at b
  have c := rk_sup_add_rk_inf (X sᶜ) (X {y}ᶜ)
  rw [h.top y i] at c
  linarith

/-- Inclusion up to zero length, from tests on complements of singletons. -/
theorem scan (r : Subrank Λ) (z s) (hz : ∀ y ∉ s, r.gap z (X {y}ᶜ) ≤ 0) :
    r.gap z (X s) ≤ 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, s = tᶜ := ⟨sᶜ, by simp⟩
  induction t, t.toFinite using Set.Finite.induction_on with
  | empty => rw [compl_empty, h.full, r.gap_of_le le_top]
  | @insert y t i _ ih =>
    rw [h.cut y i]
    simp only [mem_compl_iff, not_not] at hz ih
    have l := ih (fun x hx ↦ hz x (mem_insert_of_mem _ hx))
    simpa using (gap_two r l (hz y (mem_insert ..))).2

theorem disjoint (s) : X s ⊓ X sᶜ = ⊥ := by
  have q := h.scan (subrank Λ) (X s ⊓ X sᶜ) ∅ fun y _ ↦ by
    refine ((subrank Λ).gap_of_le ?_).le
    by_cases i : y ∈ s
    · exact inf_le_right.trans (h.mono (compl_subset_compl.mpr (singleton_subset_iff.mpr i)))
    · exact inf_le_left.trans (h.mono (subset_compl_singleton_iff.mpr i))
  rw [h.empty, (subrank Λ).gap_of_ge bot_le, sub_nonpos] at q
  exact (eq_of_le_of_rk_ge bot_le q).symm

end Lens

variable {l : t.Label G} (v : t.Valid) (g : l.Valid)

theorem lens (g : l.Valid) (A w) : Lens (l.cell A w) := by
  have rank (s) : rk (l.cell A w s) =
      rk (⊤ : (t.S A w).Cut) * (haarProb G).real s := by
    rw [Sb.rk_top]
    exact g.rank A w s.toFinite.measurableSet
  refine ⟨Sb.rk_bot _, ?_, ?_, rank⟩
  · intro s t e
    rw [← inf_eq_left, ← g.inter A w s.toFinite.measurableSet t.toFinite.measurableSet,
      inter_eq_self_of_subset_left e]
  · intro x
    apply eq_of_le_of_rk_ge le_top
    have q := rk_sup_add_rk_inf (l.cell A w {x}) (l.cell A w {x}ᶜ)
    have m := measurableSet_singleton x
    rw [← g.inter A w m m.compl, inter_compl_self, rank ∅, measureReal_empty, mul_zero,
      rank {x}, rank {x}ᶜ, ← mul_add, ← measureReal_union disjoint_compl_right m.compl,
      union_compl_self, probReal_univ, mul_one, add_zero] at q
    exact q.ge

theorem span {C : Ac} [Abel C] {X : C} {U V : Sb X} (h : (switch U V).IsGraph) :
    U ⊔ V = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y, i, _⟩ := h x
  obtain ⟨a, b⟩ := (mem_pair ..).mp i
  exact Sb.mem_sup.mpr ⟨y, a, _, b, add_sub_cancel ..⟩

include v g in
theorem sp_lens (gph : Graphs l) {p} (hp : p ∈ t.uses) (A w) {a b} (e : a ≤ b) :
    Lens (l.spCell p A w a b) := by
  have d := lens g A w
  refine ⟨Arith.rk_sb_bot, (v.places.sp_mono hp ..).comp d.mono, ?_, ?_⟩
  · intro x
    have := v.places.spec hp
    have sw := gph p hp A w a b e x
    apply span
    show (switch ((P.spec p).sp ..) ((P.spec p).sp ..)).IsGraph
    rw [← specialize_switch]
    exact sw
  · intro s
    rw [v.places.rk_sp hp, d.rank, v.places.rk_top hp, mul_assoc]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Ringlet

/-!
## Finite labels: horizon law
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Ringlet
open ArithmeticIntersections Arith _root_.Filter _root_.MeasureTheory Set
open scoped _root_.Topology

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]

open TimeGroup Multiplicative

theorem horizon {m : PrimeMotion P G} (v : m.Valid) {h}
    (ha : ∀ p ∈ m.retained, h p =ᵐ[P.law p] m.h p) (hue : Hues m.retained h) :
    m.Horizon := by
  classical
  let := Fintype.ofFinite G
  intro f cf hf
  obtain ⟨C, bd⟩ := exists_time_bound hf
  let k (y : G) (x : ℝ) := f (ofAdd x, y)
  let d (y : G) (t : ℝ) (p : Nat.Primes) :=
    deltaPrime p * (m.measure p).real {y} * k y (logPrime p-t)
  have lim (y : G) : Tendsto (fun t ↦ ∑ p ∈ primeWindow t C, d y t p) atTop
      (𝓝 ((Nat.card G : ℝ)⁻¹ * ∫ x, k y x)) := by
    have c : Continuous (k y) := cf.comp
      ((show Continuous (ofAdd : ℝ → _) from continuous_id).prodMk continuous_const)
    have b : HasCompactSupport (k y) :=
      .of_support_subset_isCompact (K := Icc (-C) C) isCompact_Icc fun x hx ↦
        abs_le.mp (bd (ofAdd x, y) hx)
    apply (hue y _ c b).congr'
    filter_upwards with t
    have zero : ∀ p ∉ primeWindow t C, d y t p = 0 := fun p hp ↦
      mul_eq_zero_of_right _ (by
        by_contra hs; exact hp (mem_primeWindow.mpr (bd (ofAdd _, y) hs)))
    rw [← show ∑' p, d y t p = _ from tsum_eq_sum zero]
    apply tsum_congr
    intro p
    dsimp only [d]
    by_cases hp : p ∈ m.retained
    · rw [indicator_of_mem hp, m.measure_of_mem hp, m.law_eq_map p (v.measurable p).aemeasurable]
      have : h p ⁻¹' {y} =ᵐ[P.law p] m.h p ⁻¹' {y} := by
        filter_upwards [ha p hp] with e he
        change (h p e ∈ ({y} : Set G)) = (m.h p e ∈ ({y} : Set G))
        rw [he]
      rw [measureReal_congr this]
      simp only [Measure.real, Measure.map_apply (v.measurable p) (measurableSet_singleton y)]
    · simp [hp, m.measure_of_notMem hp]
  have meas : ∫ z, f z ∂kappa G = ∑ y, (Nat.card G : ℝ)⁻¹ * ∫ x, k y x := by
    unfold kappa
    rw [integral_prod_symm _ (cf.integrable_of_hasCompactSupport hf),
      integral_fintype (Integrable.of_finite)]
    simp only [haarProb_real_singleton, smul_eq_mul]
    rfl
  rw [meas]
  apply (tendsto_finsetSum Finset.univ (fun y _ ↦ lim y)).congr'
  filter_upwards with t
  rw [horizonSum_eq_sum bd, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [horizonTerm, integral_fintype (Integrable.of_finite), Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ mul_assoc _ _ _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Ringlet

/-!
## Regular separation on the original tape
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Ringlet
open ArithmeticIntersections Arith _root_.Filter _root_.MeasureTheory Set
open scoped _root_.Topology

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]

/-- A finite upper bound on the degree of a quotient. -/
def Price (A : R.Bundle) (X : A.Cut) (p : ℝ) :=
  (((A.deg - p : ℝ) : EReal) ≤ A.d X)

theorem add_price (A : R.Bundle) {X Y : A.Cut} {p q}
    (hx : Price A X p) (hy : Price A Y q) (t : X ⊔ Y = ⊤) :
    Price A (X ⊓ Y) (p + q) := by
  unfold Price at *
  have g := (add_le_add hx hy).trans (A.d_add_d_le X Y)
  rw [t, A.d_top, add_comm _ (A.d _), ← EReal.coe_add] at g
  rw [show A.deg - (p + q) = (A.deg - p + (A.deg - q)) - A.deg by ring,
    EReal.coe_sub, EReal.sub_le_iff_le_add (.inl (by simp)) (.inl (by simp))]
  exact g

theorem of_tax (A : R.Bundle) (X : A.Cut) (p : ℝ)
    (h : (A.deg : EReal) - A.d X ≤ p) : Price A X p := by
  rw [EReal.sub_le_iff_le_add (.inr (by simp)) (.inr (by simp)), add_comm] at h
  rw [Price, EReal.coe_sub, EReal.sub_le_iff_le_add (.inl (by simp)) (.inl (by simp))]
  exact h

theorem price_cells {l : t.Label G} (g : l.Valid)
    (A : Box L) (w p : ℝ) (K : Set G)
    (h : ∀ x : G, (t.S A w).deg - (t.S A w).d (l.cell A w {x}ᶜ) ≤ (p : EReal)) :
    (t.S A w).Rational (l.cell A w Kᶜ) ∧
    (t.S A w).deg - ((t.S A w).d (l.cell A w Kᶜ)).toReal ≤ K.ncard * p := by
  have d := lens g A w
  have v : Price (t.S A w) (l.cell A w Kᶜ) (K.ncard * p) := by
    induction K, K.toFinite using Set.Finite.induction_on with
    | empty => simp [d.full, Price, Bundle.d_top]
    | @insert x S hx _ ih =>
      rw [d.cut x hx, ncard_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_price _ ih (of_tax _ _ _ (h x)) (d.top x hx)
  unfold Price at v
  have ne := ((EReal.bot_lt_coe _).trans_le v).ne'
  refine ⟨Bundle.d_ne_bot.mp ne, ?_⟩
  rw [sub_le_comm, ← EReal.coe_le_coe_iff, EReal.coe_toReal ((t.S A w).d_ne_top _) ne]
  exact v

-- As in Priced.separation in BaseProof.ArtinPhase, now using our cell estimate.
open Tape.Label in
theorem separate [LengthComplete R.G]
    (v : t.Valid) {l : t.Label G} (g : l.Valid) (h : Tax l) : l.Separation := by
  intro K U _ ho hku
  obtain ⟨δ, d, h⟩ := h
  refine ⟨δ, d, fun x hx dx => ?_⟩
  obtain ⟨C, h⟩ := h x hx dx
  let c (a : ℝ) := U.ncard * C * a
  have lim : Tendsto c (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous c := by unfold c; fun_prop
    simpa [c] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨c, lim, fun B e =>
    ⟨B.openBar ho.measurableSet, ?_, B.openBar_lsc _ ho, B.interiorBar_mono hku, le_rfl, ?_⟩⟩
  · have hb : l.Regular (B.bar ho.measurableSet) := by
      refine g.regular_of_fit v (w := 0) (Box.bar_le_profile _) ?_
      rw [g.slot_bar_self v]
      exact (price_cells g B 0 _ U (h B e)).1
    exact hb.congr g v (B.openBar_ae_eq _).symm
  · rw [qdeg, (g.slot_laws v B 0).of_ae_eq (B.openBar_ae_eq _), g.slot_bar_self v]
    refine (div_le_iff₀ v.mult_pos).mpr ((price_cells g B 0 _ U (h B e)).2.trans ?_)
    unfold c
    exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Ringlet

/-!
## Continuity of shifts
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Ringlet
open ArithmeticIntersections Arith _root_.Filter _root_.MeasureTheory Set
open scoped _root_.Topology

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]

/-- At least one crossing shifting by a generator (j=1), with full image. -/
def Probes (t : Tape P L) : Prop :=
  ∀ p ∈ t.uses, ∃ A C w a b, a < b ∧ Cross p 1 A C a b ∧
    (t.cross p A C w a b).Epic

theorem probes (v : t.Valid) : Probes t := by
  intro p hp
  let A : Box L := ⟨⟨0, L, v.pos, by simp⟩, 2, by norm_num⟩
  let C : Box L := ⟨A.band.shift (((1 : ℤ) : ℝ) * logPrime p), 1, by norm_num⟩
  have age : C.age < A.age := by norm_num [A, C]
  have pos : 0 < crossDepth p A C :=
    mul_pos (mul_pos (sub_pos.mpr age) (logPrime_pos p))
      (lt_min A.band.lower_pos C.band.lower_pos)
  have cr : Cross p 1 A C 0 (crossDepth p A C) := ⟨rfl, age, pos.le, by simp⟩
  exact ⟨A, C, 0, _, _, pos, cr, v.cross_epi hp cr _⟩

variable {p : Nat.Primes} {l : t.Label G} (v : t.Valid) (g : l.Valid) (gph : Graphs l)
    {h : ∀ p, P.Eval p → G} (f : Flashes l h) (hp : p ∈ t.uses)

def view (l : t.Label G) (p : Nat.Primes) (j : ℤ) (A C : Box L)
    (w a b : ℝ) (x : G) : Set (P.Eval p) :=
  {e | ∀ y : G, e.gap
    ((t.cross p A C w a b).push (l.spCell p A w a b {y * x ^ (-j)}ᶜ))
    (l.spCell p C w a b {y}ᶜ) ≤ 0}

omit [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] [Finite G] in
theorem closed {j A C w a b} (x) : IsClosed (view l p j A C w a b x) := by
  unfold view
  rw [ofPred_forall]
  exact isClosed_iInter fun _ ↦ isClosed_le (Place.Eval.continuous_gap ..) continuous_const

omit [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] in
include f hp in
theorem sees {j A C a b} (c : Cross p j A C a b) (w) :
    ∀ᵐ e ∂P.law p, e ∈ view l p j A C w a b (h p e) := by
  refine ae_all_iff.mpr fun y ↦ ?_
  filter_upwards [f p hp j A C w a b c y] with e he
  rw [e.gap_eq ((P.place p).isLocal_reduce ..), sub_nonpos]
  exact he.le

variable [EvalRank]
include v g gph hp

theorem uniq {A C w a b} (lt : a < b) (ep : (t.cross p A C w a b).Epic)
    (e : P.Eval p) {x z}
    (hx : e ∈ view l p 1 A C w a b x) (hz : e ∈ view l p 1 A C w a b z) : x = z := by
  by_contra neq
  let X := l.spCell p A w a b
  let Y := l.spCell p C w a b
  let r := e.subrank ((P.place p).isLocal_reduce a b (t.S C w).obj)
  have span : X {x⁻¹}ᶜ ⊔ X {z⁻¹}ᶜ = ⊤ :=
    (sp_lens v g gph hp A w lt.le).top _ (by simpa using Ne.symm neq)
  have trouble : r (Y {1}) ≤ 0 := by
    have q := (gap_two r (hx 1) (hz 1)).1
    rw [← Mor.push_sup] at q
    unfold X at span
    simp only [zpow_neg, zpow_one, one_mul, span, Mor.push_top, ep.range, sup_idem] at q
    have k : r.gap (Y {1}) (Y {1}ᶜ) ≤ 0 := le_trans (r.gap_mono le_top le_rfl) q
    have : r ⊥ = 0 := e.subrank_bot _
    rwa [Subrank.gap, (sp_lens v g gph hp C w lt.le).disjoint, this, sub_zero] at k
  apply trouble.not_gt
  have := v.places.spec hp
  show 0 < e.len ((P.spec p).sp ..).obj
  rw [e.len_sp, g.rank C w (measurableSet_singleton _), v.rankS,
    haarProb_real_singleton]
  exact mul_pos ((sub_pos.mpr lt).trans_le (le_max_left _ _)) (mul_pos
    (mul_pos v.mult_pos C.mass_pos) (inv_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)))

include f

theorem fix_shift (pr : Probes t) :
    ∃ k, h p =ᵐ[P.law p] k ∧ Continuous k ∧ l.LocalAt p k := by
  obtain ⟨A₀, C₀, w₀, a₀, b₀, lt, c₀, ep⟩ := pr p hp
  let V := view l p 1 A₀ C₀ w₀ a₀ b₀
  have both (e : P.Eval p) {j A C a b} (c : Cross p j A C a b) (w) :
      ∃ x, e ∈ V x ∧ e ∈ view l p j A C w a b x := by
    let U := ⋃ x, V x ∩ view l p j A C w a b x
    have cu : IsClosed U := isClosed_iUnion_of_finite fun x ↦ (closed x).inter (closed x)
    have ae : ∀ᵐ d ∂P.law p, d ∈ U := by
      filter_upwards [sees f hp c₀ w₀, sees f hp c w] with d hd₀ hd
      exact mem_iUnion.mpr ⟨_, hd₀, hd⟩
    have : e ∈ U := by
      by_contra he
      exact (cu.isOpen_compl.measure_pos (P.law p) ⟨e, he⟩).ne' ae
    exact mem_iUnion.mp this
  choose k good using show ∀ e, ∃ x, e ∈ V x from fun e ↦ by
    obtain ⟨x, hx, _⟩ := both e c₀ w₀
    exact ⟨x, hx⟩
  have u {e x} (hx : e ∈ V x) : x = k e :=
    uniq v g gph hp lt ep e hx (good e)
  refine ⟨k, (sees f hp c₀ w₀).mono fun _ hv ↦ u hv, ?_, ⟨?_, ?_⟩⟩
  · refine continuous_iff_isClosed.mpr fun s _ ↦ ?_
    have : k ⁻¹' s = ⋃ x : s, V x := by
      ext e
      rw [mem_preimage, mem_iUnion]
      refine ⟨fun i ↦ ⟨⟨_, i⟩, good e⟩, ?_⟩
      rintro ⟨⟨x, i⟩, hx⟩
      rwa [← u hx]
    rw [this]
    exact isClosed_iUnion_of_finite fun x ↦ closed x.val
  · intro A w a b s le _
    exact (sp_lens v g gph hp A w le).disjoint _
  · intro j A C w a b s e c _
    obtain ⟨x, hx, test⟩ := both e c w
    rw [u hx] at test
    dsimp only
    have lc := (P.place p).isLocal_reduce a b (t.S C w).obj
    rw [← sub_eq_zero, ← e.gap_eq lc]
    refine le_antisymm ?_ (e.gap_nonneg lc ..)
    apply (sp_lens v g gph hp C w c.le).scan (e.subrank lc)
    intro y hy
    refine le_trans ?_ (test y)
    apply e.gap_mono lc _ le_rfl
    apply Mor.push_mono
    apply (sp_lens v g gph hp A w c.le).mono
    rw [subset_compl_singleton_iff, mem_preimage, zpow_neg, inv_mul_cancel_right]
    exact hy

omit hp

/-- The Phase on our *original* (possibly narrow) tape. -/
public theorem phase [LengthComplete R.G] (hue : Hues t.uses h) (tax : Tax l) :
    ∃ m, l.Phase m ∧ m.retained = t.uses ∧ ∀ p ∈ t.uses, h p =ᵐ[P.law p] m.h p := by
  have s := separate v g tax
  have pr := probes v
  have fix (p) : ∃ k, Continuous k ∧ (p ∈ t.uses → h p =ᵐ[P.law p] k ∧ l.LocalAt p k) := by
    by_cases q : p ∈ t.uses
    · obtain ⟨k, a, c, r⟩ := fix_shift v g gph f q pr
      exact ⟨k, c, fun _ ↦ ⟨a, r⟩⟩
    · exact ⟨fun _ ↦ 1, continuous_const, fun i ↦ (q i).elim⟩
  choose k ck hk using fix
  let m : PrimeMotion P G := ⟨t.uses, k⟩
  have mv : m.Valid := ⟨v.places, v.sparse, fun _ ↦ ck _, fun p ↦ (ck p).measurable⟩
  have ha : ∀ p ∈ t.uses, h p =ᵐ[P.law p] k p := fun p hp ↦ (hk p hp).1
  exact ⟨m, ⟨⟨v, mv, g, s, Subset.rfl, fun hp ↦ (hk _ hp).2⟩, horizon mv ha hue⟩, rfl, ha⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Ringlet
