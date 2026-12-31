module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-!
# From single experiments to mean pressure

Suppose we can measure a length for each possible array A in each evaluation X,
through indices i; and that a countable family suffices to capture the
sup limiting length at each sequence of evaluations, and that we can
combine two arrays. Then difference bounds on limiting pressures
pass to mean pressures (mean over evaluations *before* taking the limit
or supremum). Even certain nonlinear mean functionals are allowed;
thus one also has the choice to use upper expectations if
measurability of experiments is not clear.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter
open scoped Topology

/-- Range bounded. -/
def Boxed {X : Type*} (f : X → ℝ) :=
  ∃ a b, ∀ x, f x ∈ Set.Icc a b

structure Statistic (X : Type*) where
  mean : (X → ℝ) → ℝ
  zero : mean (fun _ => 0) = 0
  sub_le : ∀ {f g c}, Boxed f → Boxed g → (∀ x, f x - g x ≤ c) → mean f - mean g ≤ c
  scale : ∀ {f c}, Boxed f → 0 ≤ c → mean (fun x => c * f x) = c * mean f

def Statistic.pin {X} (x : X) : Statistic X where
  mean f := f x
  zero := rfl
  sub_le _ _ h := h x
  scale _ _ := rfl

lemma Statistic.mono {X} (m : Statistic X) {f g} (hf : Boxed f) (hg : Boxed g)
    (h : ∀ x, f x ≤ g x) : m.mean f ≤ m.mean g :=
  sub_nonpos.mp (m.sub_le hf hg fun x => sub_nonpos.mpr (h x))

namespace PressureStat

variable {I : Type*} {X : I → Type*} {A B : Type*} (U : UFrame I)
  (L : A → ∀ i, X i → ℝ)
  (m : ∀ i, Statistic (X i))

def seen (a : A) (x : ∀ i, X i) :=
  limUnder U.f fun i => L a i (x i)

/-- Pressure in mean length. -/
def pressure :=
  ⨆ a, limUnder U.f (fun i => (m i).mean (L a i))

/-- Reporting nonnegative lengths bounded by 'p'.
The bound p is sharp in each experiment using a countable set of arrays.
-/
structure Reports (p : (∀ i, X i) → ℝ) : Prop where
  converge : ∀ a x, ∃ r ∈ Set.Icc 0 (p x), Tendsto (fun i => L a i (x i)) U.f (𝓝 r)
  bounded : ∃ c, ∀ x, p x ≤ c
  combine : Directed (· ≤ ·) (seen U L)
  dense : ∃ s : Set A, s.Countable ∧ ∀ x y, y < p x → ∃ a ∈ s, y < seen U L a x

variable {U L}

/-- Compactness for countably many witnesses. -/
private lemma reduce_aux [U.CI] [∀ i, Nonempty (X i)]
    (P : ℕ → ∀ i, X i → Prop)
    (h : ∀ x : ∀ i, X i, ∃ n, ∀ᶠ i in U.f, P n i (x i)) :
    ∃ n, ∀ᶠ i in U.f, ∀ x, ∃ k ∈ Finset.range n, P k i x := by
  classical
  by_contra hno
  let bad i n := ∃ x, ∀ k ∈ Finset.range n, ¬ P k i x
  have hb n : ∀ᶠ i in U.f, bad i n := by
    refine (Ultrafilter.eventually_or.mp
      (Eventually.of_forall fun i => em (∀ x, ∃ k ∈ Finset.range n, P k i x))
      |>.resolve_left (fun H => hno ⟨n,H⟩)).mono ?_
    intro i
    simp [bad]
  obtain ⟨b,t⟩ := UFrame.CI.exists_tendsto U
  let n i := Nat.findGreatest (bad i) (b i)
  have bd (i) : bad i (n i) :=
    Nat.findGreatest_spec (P := bad i) (Nat.zero_le _) (by simp [bad])
  choose x hx using bd
  obtain ⟨k,hk⟩ := h x
  obtain ⟨i,hi,hb',hb''⟩ := (hk.and ((hb (k+1)).and
    (t.eventually (eventually_ge_atTop (k+1))))).exists
  exact hx i k (Finset.mem_range.mpr (Nat.le_findGreatest hb'' hb')) hi

variable {p q : (∀ i, X i) → ℝ} {R : B → ∀ i, X i → ℝ}

namespace Reports

lemma tendsto (h : Reports U L p) (a x) :
    Tendsto (fun i => L a i (x i)) U.f (𝓝 (seen U L a x)) := by
  obtain ⟨r,-,t⟩ := h.converge a x
  simpa only [seen,t.limUnder_eq] using t

lemma le (h : Reports U L p) (a x) : seen U L a x ≤ p x := by
  obtain ⟨r,H,t⟩ := h.converge a x
  simpa only [seen,t.limUnder_eq] using H.2

lemma pressure_pin (h : Reports U L p) (x : ∀ i, X i) :
    pressure U L (fun i => .pin (x i)) = p x := by
  obtain ⟨s,-,hs⟩ := h.dense
  obtain ⟨a,-⟩ := hs x _ (sub_lt_self _ zero_lt_one)
  have : Nonempty A := ⟨a⟩
  change (⨆ a, seen U L a x) = p x
  apply (ciSup_le (fun a => h.le a x)).antisymm
  refine le_of_forall_lt_imp_le_of_dense fun y hy => ?_
  obtain ⟨b,-,hb⟩ := hs x y hy
  refine hb.le.trans (le_ciSup (f := fun a => seen U L a x) ?_ b)
  exact ⟨p x, by rintro _ ⟨c,rfl⟩; exact h.le c x⟩

variable [∀ i, Nonempty (X i)]

lemma countable_test (h : Reports U L p) :
    ∃ t : ℕ → A, ∀ x y, y < p x → ∃ n, y < seen U L (t n) x := by
  obtain ⟨s,hc,h⟩ := h.dense
  obtain ⟨a,ha,-⟩ := h (Classical.ofNonempty) _ (sub_lt_self _ zero_lt_one)
  obtain ⟨t,rfl⟩ := hc.exists_eq_range ⟨a,ha⟩
  exact ⟨t,by simpa using h⟩

lemma nonempty (h : Reports U L p) : Nonempty A :=
  let ⟨t,_⟩ := h.countable_test
  ⟨t 0⟩

lemma reduce [U.CI] (h : Reports U L p)
    (b : ∀ i, X i → ℝ)
    (hb : ∀ x : ∀ i, X i, ∃ r < p x, Tendsto (fun i => b i (x i)) U.f (𝓝 r)) :
    ∃ a, ∀ᶠ i in U.f, ∀ x, b i x < L a i x := by
  obtain ⟨t,ht⟩ := h.countable_test
  obtain ⟨f,hf⟩ := exists_surjective_nat (ℕ × ℕ)
  let ε (k : ℕ) := 1 / ((k:ℝ)+1)
  obtain ⟨N,hN⟩ : ∃ n, ∀ᶠ i in U.f, ∀ x, ∃ k ∈ Finset.range n,
      ε (f k).2 < L (t (f k).1) i x - b i x := by
    apply reduce_aux
    intro x
    obtain ⟨r,hr,tr⟩ := hb x
    obtain ⟨m,hm⟩ := ht x _ hr
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hm)
    obtain ⟨n,e⟩ := hf (m,k)
    refine ⟨n,?_⟩
    simp only [e]
    exact ((h.tendsto _ _).sub tr).eventually (lt_mem_nhds hk)
  have step (n : ℕ) : ∃ a, ∀ k < n, seen U L (t (f k).1) ≤ seen U L a := by
    induction n with
    | zero => exact ⟨t 0,by simp⟩
    | succ n ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨c,hc,hc'⟩ := h.combine a (t (f n).1)
      refine ⟨c,fun k hk => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with e|rfl
      exact (ha _ e).trans hc
      exact hc'
  obtain ⟨a,ha⟩ := step N
  have close : ∀ᶠ i in U.f, ∀ k ∈ Finset.range N, ∀ x,
      L (t (f k).1) i x - L a i x < ε (f k).2 := by
    refine (eventually_all_finset _).mpr fun k hk => U.eventually_forall.mpr fun x =>
      ((h.tendsto _ x).sub (h.tendsto a x)).eventually
        (gt_mem_nhds ((sub_nonpos.mpr (ha _ (Finset.mem_range.mp hk) x)).trans_lt ?_))
    unfold ε
    positivity
  refine ⟨a,?_⟩
  filter_upwards [close,hN] with i hi hn x
  obtain ⟨k,hk,g⟩ := hn x
  exact (sub_lt_sub_iff_left _).mp ((hi _ hk x).trans g)

lemma range (h : Reports U L p) :
    ∃ D, ∀ a, ∀ᶠ i in U.f, ∀ x, L a i x ∈ Set.Icc (-1) D := by
  obtain ⟨c,hc⟩ := h.bounded
  refine ⟨c+1,fun a => U.eventually_forall.mpr fun x => ?_⟩
  obtain ⟨r,hr,tr⟩ := h.converge a x
  exact tr.eventually (Icc_mem_nhds ((neg_lt_zero.mpr zero_lt_one).trans_le hr.1)
    (hr.2.trans_lt ((hc x).trans_lt (lt_add_one c))))

lemma boxed (h : Reports U L p) (a) : ∀ᶠ i in U.f, Boxed (L a i) :=
  let ⟨_,H⟩ := h.range
  (H a).mono fun _ g => ⟨_,_,g⟩

lemma mean_dense (h : Reports U L p) :
    (∀ a, ∃ r ≤ pressure U L m, Tendsto (fun i => (m i).mean (L a i)) U.f (𝓝 r)) ∧
    (∀ y < pressure U L m, ∃ a r, y < r ∧ Tendsto (fun i => (m i).mean (L a i)) U.f (𝓝 r)) := by
  obtain ⟨D,hD⟩ := h.range
  have : Nonempty A := h.nonempty
  let y a i := (m i).mean (L a i)
  have t (a) : limUnder U.f (y a) ≤ D ∧ Tendsto (y a) U.f (𝓝 (limUnder U.f (y a))) := by
    have hy : ∀ᶠ i in U.f, y a i ∈ Set.Icc (-1) D := by
      filter_upwards [hD a] with i hi
      have b : Boxed _ := ⟨_,_,hi⟩
      have z : Boxed (fun _ : X i => 0) := ⟨0,0,fun _ => ⟨le_rfl,le_rfl⟩⟩
      constructor
      · simpa only [Statistic.zero,zero_sub,neg_le_neg_iff] using
          ((m i).sub_le z b (c := - -1) (fun x => by
            simpa using neg_le_neg (hi x).1))
      · simpa only [Statistic.zero,sub_zero] using
          ((m i).sub_le b z (c := D) (fun x => by simpa using (hi x).2))
    obtain ⟨r,hr,g⟩ := isCompact_Icc.ultrafilter_le_nhds (U.ultra.map (y a))
      (le_principal_iff.mpr hy)
    have g' : Tendsto (y a) U.f (𝓝 r) := g
    rw [g'.limUnder_eq]
    exact ⟨hr.2,g'⟩
  constructor
  · intro a
    have hb : BddAbove (Set.range fun a => limUnder U.f (y a)) :=
      ⟨D, by rintro _ ⟨a,rfl⟩; exact (t a).1⟩
    exact ⟨_,le_ciSup hb a,(t a).2⟩
  · intro c hc
    obtain ⟨a,ha⟩ := exists_lt_of_lt_ciSup hc
    exact ⟨a,_,ha,(t a).2⟩

theorem transfer [U.CI] (h : Reports U L p) (k : Reports U R q)
    {c : ℝ} (hp : ∀ x, p x - q x ≤ c) :
    pressure U L m - pressure U R m ≤ c := by
  by_contra! e
  obtain ⟨d,hd,e⟩ := exists_between e
  obtain ⟨a,r,hr,tr⟩ := (h.mean_dense m).2 _ (lt_sub_iff_add_lt.mp e)
  obtain ⟨b,hb⟩ := k.reduce (fun i x => L a i x - d) fun x =>
    ⟨seen U L a x - d, sub_lt_iff_lt_add.mpr <|
       (h.le a x).trans_lt <| (sub_lt_iff_lt_add'.mp ((hp x).trans_lt hd)),
      (h.tendsto a x).sub_const d⟩
  obtain ⟨s,hs,ts⟩ := (k.mean_dense m).1 b
  have : r - s ≤ d := by
    apply le_of_tendsto (tr.sub ts)
    filter_upwards [hb,h.boxed a,k.boxed b] with i hi hL hR
    exact (m i).sub_le hL hR fun x => (sub_lt_comm.mp (hi x)).le
  exact hr.not_ge ((sub_le_iff_le_add.mp this).trans (by gcongr))

/-- In particular, if every scalar evaluation sequence has pressure >c,
a *single* array works for every evaluation and statistic (through U). -/
theorem uniform_gt [U.CI] (h : Reports U L p)
    {c : ℝ} (hp : ∀ x, c < p x) :
    ∃ a, ∀ᶠ i in U.f, ∀ x, c < L a i x :=
  h.reduce _ fun x => ⟨_,hp x,tendsto_const_nhds⟩

theorem eq_const [U.CI] (h : Reports U L p) {c : ℝ}
    (hp : ∀ x, p x = c) :
    pressure U L m = c := by
  let Z : Unit → ∀ i, X i → ℝ := fun _ _ _ => 0
  have g : limUnder U.f (fun _ => (0:ℝ)) = 0 := tendsto_const_nhds.limUnder_eq
  have z : Reports U Z (fun _ => 0) := {
    converge _ _ := ⟨_,⟨le_rfl,le_rfl⟩,tendsto_const_nhds⟩
    bounded := ⟨0,fun _ => le_rfl⟩
    combine := by rintro ⟨⟩ ⟨⟩; exact ⟨(),le_rfl,le_rfl⟩
    dense := ⟨{()},Set.countable_singleton _,fun x y hy => ⟨(),rfl,by simpa [seen,Z,g]⟩⟩
  }
  have e : pressure U Z m = 0 := by simp [pressure,Z,Statistic.zero,g]
  apply le_antisymm
  · simpa [e] using h.transfer m z (c := c) (fun x => by simp [hp])
  · simpa [e] using z.transfer m h (c := -c) (fun x => by simp [hp])

end Reports

end PressureStat

end OAI.NumberTheory.Langlands.LatticeModifications
