module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Print
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Ruler.Typical
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Price
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Marker
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.ForwardCore

/-!
# Typical stipends

Fee estimates along typical configs. Scalar left-decay is obtained for
all positions in a tail using summable budgets. For marker estimates
we use the positions ultrafilter. To obtain efficient estimates for
a probe with those positions we also select an outer subsequence.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {s : Signal} {L : ℝ}
    {B C : Box L} {p : Nat.Primes} {d : ℝ} {j : ℤ} {q : Probe L}
variable {A : Type} [PartialOrder A] [BoundedOrder A] {r : Ruler A}
variable {w : Paint r Trial} {T : Layer A → ℕ → SlotTape R L Trial} {c : r.Config}

structure Stipend (a : Atlas Trial) (w : Paint r Trial)
    (T : Layer A → ℕ → SlotTape R L Trial) (c : r.Config) (q : Probe L) : Prop where
  valid : q.Valid
  scalar (n : ℕ) {B : Box L} : RatBox B → B.mass < n + 1 → ∀ ε > 0,
    ∀ᶠ z : ℤ in atTop, ∀ᶠ l in c.layers,
      Paid (T l n).base ((T l n).slot (B.shift (-(z : ℝ)))) ε
  marker (n : ℕ) {B : Box L} : RatBox B → B.mass < n + 1 →
    ∀ u ∈ a.sets, ∀ ε > 0, ∃ M : ℝ,
      (∀ᶠ l in c.layers, (T l n).Offer B u ε M) ∧
      ∀ᶠ z : ℤ in (q.innerU : Filter ℤ),
        ∀ᶠ l in c.layers, (T l n).Offer (B.shift (-(z : ℝ))) u ε ε ∧
          (T l n).Offer (B.shift z) u ε (M * Real.exp z)
  eff (n) : ∀ u ∈ a.sets, ∀ ε > 0, ∀ᶠ i in q.flt,
    ∀ᶠ l in c.layers, (T l n).Efficient (w.law l) q u ε i


namespace Layered

open Ruler
variable (g : Layered s P w q T)
include g

private theorem scalar_one (n : ℕ) (hr : RatBox B) (hb : B.mass < n + 1)
    {ε} (hp : 0 < ε) :
    ∀ᶠ c in r.choices, ∀ᶠ z : ℤ in atTop, ∀ᶠ l in c.layers,
      Paid (T l n).base ((T l n).slot (B.shift (-(z : ℝ)))) ε := by
  obtain ⟨M,h⟩ := (g.quota n).scalar hr hb
  let f (i : ℕ) := |M| * Real.exp (-i) / ε
  have fs : Summable f := (Real.summable_exp_neg_nat.mul_left _).div_const _
  have t (i : ℕ) : r.Most (fun l =>
      Paid (T l n).base ((T l n).slot (B.shift (-(i : ℝ)))) ε) (f i) := by
    obtain ⟨d,b,p⟩ := h (-i)
    simp only [Int.cast_neg, Int.cast_natCast] at b p
    refine b.most hp (fun l => ?_) (fun l lt => (p l).mono lt.le) ?_
    · exact EReal.coe_nonneg.mp (le_trans
        (EReal.neg_nonneg.mpr (((g.tower l).valid n).neutral.nonpos _)) (p l))
    · rw [show ε * f i = _ from mul_div_cancel₀ _ hp.ne']
      gcongr
      exact le_abs_self M
  rw [Ruler.eventually_iff]
  intro b pb
  obtain ⟨k,hk⟩ := ((tendsto_sum_nat_add f).eventually_lt_const pb).exists
  have fs' := (summable_nat_add_iff k).mpr fs

  refine (Typical.forall_countable (fun i => (t (i+k)).typical) (fun u =>
    (fs'.sum_le_tsum u (fun _ _ => by dsimp only [f]; positivity)).trans hk.le)).mono ?_ le_rfl
  intro c hc
  filter_upwards [eventually_ge_atTop (k : ℤ)] with z hz
  obtain ⟨i,rfl⟩ : ∃ i : ℕ, z = ((i+k : ℕ) : ℤ) :=
    ⟨z.toNat-k,by omega⟩
  simpa only [Int.cast_natCast] using hc i

private theorem marker_one (n : ℕ) (hr : RatBox B) (hb : B.mass < n + 1)
    {u} (hu : MeasurableSet u) {ε} (hp : 0 < ε) :
    ∀ᶠ c in r.choices, ∃ M,
      (∀ᶠ l in c.layers, (T l n).Offer B u ε M) ∧
      ∀ᶠ z : ℤ in c.positions,
        ∀ᶠ l in c.layers, (T l n).Offer (B.shift (-(z : ℝ))) u ε ε ∧
          (T l n).Offer (B.shift z) u ε (M * Real.exp z) := by
  rw [Ruler.eventually_iff]
  intro b pb
  let d := min ε (b/3)
  have de : d ≤ ε := min_le_left ..
  obtain ⟨M,h⟩ := (g.quota n).marker hr hb hu d (by unfold d; positivity)
  have cost : d + (d+d) ≤ b := by linarith [show d ≤ b/3 from min_le_right ..]
  refine ⟨_,fun z => ((h 0).and ((h (-z)).and (h z))).mono (fun _ t => t) cost, ?_⟩
  have lim : Tendsto (fun z : ℤ => M * Real.exp (-(z : ℝ))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      tendsto_intCast_atTop_atTop).const_mul M
  intro c he
  refine ⟨M,?_,?_⟩
  · obtain ⟨_,e⟩ := he.exists
    filter_upwards [e] with l s
    have a := s.1
    rw [Int.cast_zero, Real.exp_zero, mul_one, show B.shift 0 = B by ext <;> simp] at a
    exact a.mono de le_rfl

  · filter_upwards [he,(lim.eventually_lt_const hp).filter_mono c.large] with z e fee
    filter_upwards [e] with l s
    rw [Int.cast_neg] at s
    exact ⟨s.2.1.mono de fee.le,s.2.2.mono de le_rfl⟩

omit g in
private theorem outer_select {ι : Type} [Countable ι]
    {X : Type} {f : Filter ℕ} [f.NeBot] {x : ℕ → X} {l : Filter X}
    [l.IsCountablyGenerated] (lim : Tendsto x f l)
    {J : ι → ℕ → r.Config → Prop}
    (h : ∀ i ε, 0 < ε → ∀ᶠ k in f, r.Typical (J i k) ε) :
    ∀ᶠ c in r.choices, ∃ v : Ultrafilter ℕ, Tendsto x v l ∧
      ∀ i, ∀ᶠ k in (v : Filter ℕ), J i k c := by
  classical
  rw [Ruler.eventually_iff]
  intro b p
  obtain ⟨s,hs⟩ := l.exists_antitone_basis
  let Z := ℕ × Finset ι
  let D := (z : Z) × (z.2)
  obtain ⟨d,pd,sd⟩ := (countable_univ (α := D)).exists_pos_forall_sum_le p
  have pick (z : Z) : ∃ k, x k ∈ s z.1 ∧ ∀ i : z.2, r.Typical (J i k) (d ⟨z,i⟩) :=
    ((lim.eventually (hs.mem _)).and (eventually_all.mpr fun i : z.2 => h i _ (pd ⟨z,i⟩))).exists
  choose k hk t using pick
  have a : r.Typical (fun c => ∀ e : D, J e.2 (k e.1) c) b :=
    Typical.forall_countable (f := d) (fun _ => t _ _) (fun u => sd u (subset_univ _))

  refine a.mono (fun c ok => ⟨(Ultrafilter.of atTop).map k,?_,?_⟩) le_rfl
  · intro u hu
    obtain ⟨m,sub⟩ := hs.mem_iff.mp hu
    change ∀ᶠ z in (Ultrafilter.of (atTop : Filter Z) : Filter Z), x (k z) ∈ u
    apply (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop (m, (∅ : Finset ι))] with z hz
    exact sub (hs.antitone hz.1 (hk z))
  · intro i
    change ∀ᶠ z in (Ultrafilter.of (atTop : Filter Z) : Filter Z), J i (k z) c
    apply (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop ((0:ℕ), ({i} : Finset ι))] with z hz
    exact ok ⟨z,i,hz.2 (Finset.mem_singleton_self _)⟩

private abbrev Tiny := {x : ℚ // (0:ℝ) < x}

private theorem outer (a : Atlas Trial) (ha : a.sets.Countable) :
    ∀ᶠ c in r.choices, ∃ q' : Probe L, q'.Valid ∧ q'.innerU = c.pos ∧
      ∀ n, ∀ u ∈ a.sets, ∀ ε > 0, ∀ᶠ i in q'.flt, ∀ᶠ l in c.layers,
        (T l n).Efficient (w.law l) q' u ε i := by
  have := ha.to_subtype
  let J (i : ℕ × a.sets × Tiny) (k : ℕ) (c : r.Config) :=
    ∀ᶠ z in c.positions, ∀ᶠ l in c.layers,
      (T l i.1).Efficient (w.law l) q i.2.1 i.2.2.val (k,z)

  have t i ε (p : 0 < ε) : ∀ᶠ k in q.outer, r.Typical (J i k) ε := by
    filter_upwards [(g.quota i.1).efficient (a.meas i.2.1.property)
      _ (lt_min i.2.2.property p)] with k hk
    unfold J
    exact ⟨_,fun n => (hk n).mono (fun _ h => h.mono (min_le_left ..)) (min_le_right ..),
      fun _ h => h⟩
  filter_upwards [outer_select (g.probe.narrow.prodMk_nhds g.probe.thin) t] with c hc
  obtain ⟨v,lim,e⟩ := hc
  refine ⟨⟨v,c.pos,q.ref⟩, ⟨c.large,g.probe.lo,lim.fst_nhds,lim.snd_nhds,g.probe.rational⟩, rfl,?_⟩
  intro n u hu ε p
  obtain ⟨x,xp,xe⟩ := exists_rat_btwn p
  apply Probe.eventually
  exact (e (n,⟨u,hu⟩,⟨x,xp⟩)).mono fun _ h =>
    h.mono fun _ h => h.mono fun _ h => h.mono xe.le

theorem stipend (a : Atlas Trial) (ha : a.sets.Countable) :
    ∀ᶠ c in r.choices, ∃ q', Stipend a w T c q' := by
  have := ha.to_subtype
  have : Countable {B : Box L // RatBox B} := countable_ratBox.to_subtype
  let I := (n : ℕ) × {B : {B : Box L // RatBox B} // B.val.mass < n+1} × Tiny
  filter_upwards [g.outer a ha, eventually_countable_forall.mpr (fun i : I =>
      g.scalar_one i.1 i.2.1.val.property i.2.1.property i.2.2.property),
    eventually_countable_forall.mpr (fun z : I × a.sets =>
      g.marker_one z.1.1 z.1.2.1.val.property z.1.2.1.property (a.meas z.2.property)
        z.1.2.2.property)] with c o e f
  obtain ⟨q',v,eq,eff⟩ := o
  refine ⟨q',v,?_,?_,eff⟩
  · intro n B hr hb ε p
    obtain ⟨x,xp,xe⟩ := exists_rat_btwn p
    exact (e ⟨n,⟨⟨B,hr⟩,hb⟩,⟨x,xp⟩⟩).mono fun _ h => h.mono fun _ z => z.mono xe.le

  · intro n B hr hb u hu ε p
    obtain ⟨x,xp,xe⟩ := exists_rat_btwn p
    obtain ⟨M,h,k⟩ := f (⟨n,⟨⟨B,hr⟩,hb⟩,⟨x,xp⟩⟩,⟨u,hu⟩)
    rw [eq]
    exact ⟨M,h.mono (fun _ z => z.mono xe.le le_rfl),
      k.mono fun _ y => y.mono fun _ z => ⟨z.1.mono xe.le xe.le,z.2.mono xe.le le_rfl⟩⟩

end Layered

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector
