module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Price
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Pulse pricing

Web abstraction, gluing ideal meters across laboratories. A deal
asserts availability of demands in all labs at given budget. In
addition to the explicit purchase fee the budget must cover
increments in context prices in all labs (uniform upper bound; e.g.,
for adding a tap, the capacity or the relevant fraction of it). There
is a distinguished lab (`z`, the zoom) where we will need to exhibit
*lower* bounds too.

The deal further allows the participant to upgrade demands from
`ask` to `pool` twice removed from the physical realization, in the
ideal zoom price model. This lets us impose locally justified, purely
logical upgrade taps for price recovery arguments without having to
include those taps in the pulse exports (`ask`). The upgrade cost is
also budgeted for. This cost is itself a guaranteed **upper bound on
the price increment in any context satisfying asks**, in particular
at any time.

Here, as throughout the ideal model, an increment bound is a
bound on the total-price change; no dynamic strategy is required.

`W.buy` is availability of purchase. In the application, this
means that the asks are exportable lists of tests whose discrepancy
in transfer is covered by the fee, in an additive-compatible form.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
open MT

structure Web where
  Lab : Type
  z : Lab
  B : Lab → Bank
  p : Nat.Primes
  δ : ℝ
  c : ℝ
  R : ℝ
  buy : (∀ i, Ctx (B i)) → ℝ → Prop

class Market (W : Web) : Prop where
  top : W.buy ⊤ 0
  add : ∀ {C f D g}, W.buy C f → W.buy D g → W.buy (C ⊓ D) (f+g)

@[ext]
structure Deal (W : Web) where
  ask : ∀ i, Ctx (W.B i)
  pool : Ctx (W.B W.z)
  budget : ℝ

variable {W : Web}

def Δ {B : Bank} (δ : ℝ) (E D : Ctx B) : ℝ :=
  price δ (E ⊓ D) - price δ E

lemma Δ_top {B : Bank} (δ : ℝ) (E : Ctx B) : Δ δ E ⊤ = 0 := by
  rw [Δ, inf_top_eq, sub_self]

lemma Δ_inf {B : Bank} (δ : ℝ) (E C D : Ctx B) :
    Δ δ E (C ⊓ D) = Δ δ E C + Δ δ (E ⊓ C) D := by
  unfold Δ
  rw [add_comm, sub_add_sub_cancel, inf_assoc]

lemma _root_.OAI.NumberTheory.Langlands.WeightMonodromy.MT.UsesCtx.inf {B : Bank} {s} {C D : Ctx B}
    (hC : UsesCtx s C) (hD : UsesCtx s D) : UsesCtx s (C ⊓ D) :=
  hC.and hD

namespace Deal

structure Good (D : Deal W) (s : Set ℕ) : Prop where
  ask (i) : UsesCtx s (D.ask i)
  pool : UsesCtx s D.pool
  claim : D.pool ≤ D.ask W.z
  paid : ∃ f g, W.buy D.ask f ∧
    (∀ E, UsesCtx Set.univ E → E ≤ D.ask W.z → Δ W.δ E D.pool ≤ g) ∧
    (∀ i E, UsesCtx Set.univ E → f + g + Δ W.δ E (D.ask i) ≤ D.budget)

/-- The zoom pool has lower bound even when added after existing
demands unrelated to the keys in `s`. -/
def Earn (D : Deal W) (s : Set ℕ) (loss : ℝ) : Prop :=
  ∀ E, UsesCtx sᶜ E → D.budget - loss ≤ Δ W.δ E D.pool
instance : Zero (Deal W) := ⟨⟨⊤,⊤,0⟩⟩
instance : Add (Deal W) :=
  ⟨fun x y => ⟨x.ask ⊓ y.ask,x.pool ⊓ y.pool,x.budget+y.budget⟩⟩

@[simp] lemma ask_zero : ask (0 : Deal W) = ⊤ := rfl
@[simp] lemma pool_zero : pool (0 : Deal W) = ⊤ := rfl
@[simp] lemma budget_zero : budget (0 : Deal W) = 0 := rfl
@[simp] lemma ask_add (x y : Deal W) : (x+y).ask = x.ask ⊓ y.ask := rfl
@[simp] lemma pool_add (x y : Deal W) : (x+y).pool = x.pool ⊓ y.pool := rfl
@[simp] lemma budget_add (x y : Deal W) : (x+y).budget = x.budget+y.budget := rfl

instance : AddCommMonoid (Deal W) where
  zero_add _ := Deal.ext (top_inf_eq _) (top_inf_eq _) (zero_add _)
  add_zero _ := Deal.ext (inf_top_eq _) (inf_top_eq _) (add_zero _)
  add_assoc _ _ _ := Deal.ext (inf_assoc ..) (inf_assoc ..) (add_assoc ..)
  add_comm _ _ := Deal.ext (inf_comm ..) (inf_comm ..) (add_comm ..)
  nsmul := nsmulRec

variable {s t : Set ℕ} {x y : Deal W}

lemma Good.zero [Market W] : Good (0 : Deal W) s :=
  ⟨fun _ => UsesCtx.top, UsesCtx.top, le_rfl,
   0, 0, Market.top, by simp [Δ_top], by simp [Δ_top]⟩

lemma Earn.zero : Earn (0 : Deal W) s 0 := by
  intro E _
  rw [budget_zero, pool_zero, Δ_top, sub_self]

lemma Good.mono (hx : x.Good s) (hst : s ⊆ t) : x.Good t :=
  ⟨fun i => (hx.ask i).mono hst, hx.pool.mono hst, hx.claim, hx.paid⟩

lemma Earn.mono {a} (hx : x.Earn s a) (hst : s ⊆ t) : x.Earn t a :=
  fun E hE => hx E (hE.mono (Set.compl_subset_compl.mpr hst))

lemma Earn.weaken {a b} (hx : x.Earn s a) (hab : a ≤ b) : x.Earn s b :=
  fun E hE => (sub_le_sub le_rfl hab).trans (hx E hE)

lemma Good.add [Market W] (hx : x.Good s) (hy : y.Good s) : (x+y).Good s := by
  obtain ⟨f,g,b,h,k⟩ := hx.paid
  obtain ⟨f',g',b',h',k'⟩ := hy.paid
  refine ⟨fun i => (hx.ask i).inf (hy.ask i), hx.pool.inf hy.pool, inf_le_inf hx.claim hy.claim,
    f+f', g+g', Market.add b b', ?_, ?_⟩
  · intro E hE he
    rw [ask_add, Pi.inf_apply, le_inf_iff] at he
    rw [pool_add, Δ_inf]
    exact add_le_add (h E hE he.1)
      (h' _ (hE.inf hx.pool.globalize) (inf_le_left.trans he.2))
  · intro i E hE
    rw [ask_add, Pi.inf_apply, Δ_inf, budget_add, add_add_add_comm f, add_add_add_comm (f+g)]
    exact add_le_add (k i E hE) (k' i _ (hE.inf (hx.ask i).globalize))

lemma Good.merge [Market W] (hx : x.Good s) (hy : y.Good t) : (x+y).Good (s ∪ t) :=
  (hx.mono Set.subset_union_left).add (hy.mono Set.subset_union_right)

lemma Earn.add {a b} (hx : x.Earn s a) (hy : y.Earn t b)
    (hx' : UsesCtx tᶜ x.pool) : (x+y).Earn (s ∪ t) (a+b) := by
  intro E hE
  rw [pool_add, Δ_inf, budget_add, add_sub_add_comm]
  rw [Set.compl_union] at hE
  exact add_le_add (hx E (hE.mono Set.inter_subset_left))
    (hy _ ((hE.mono Set.inter_subset_right).inf hx'))

/-- Ask without a separate upgrade. -/
def plain (C : ∀ i, Ctx (W.B i)) (a : ℝ) : Deal W :=
  ⟨C,C W.z,a⟩

lemma good_plain {C : ∀ i, Ctx (W.B i)} {a f : ℝ}
    (hs : ∀ i, UsesCtx s (C i)) (buy : W.buy C f)
    (cost : ∀ i E, UsesCtx Set.univ E → f + Δ W.δ E (C i) ≤ a) :
    (plain C a).Good s := by
  refine ⟨hs, hs _, le_rfl, f, 0, buy, ?_, by rw [add_zero]; exact cost⟩
  intro E _ he
  change E ≤ C W.z at he
  change Δ W.δ E (C W.z) ≤ 0
  rw [Δ, inf_eq_left.mpr he, sub_self]

/-- Add a coupon of price `g`, upgrading the pool. -/
def upgrade (x : Deal W) (D : Ctx (W.B W.z)) (g : ℝ) : Deal W :=
  ⟨x.ask, x.pool ⊓ D, x.budget + g⟩

lemma Good.upgrade (hx : x.Good s) {D : Ctx (W.B W.z)} {c}
    (hs : UsesCtx s D) (h : ∀ E, UsesCtx Set.univ E → E ≤ x.pool → Δ W.δ E D ≤ c) :
    (x.upgrade D c).Good s := by
  obtain ⟨f,g,b,h',k⟩ := hx.paid
  refine ⟨hx.ask, hx.pool.inf hs, inf_le_left.trans hx.claim,
    f, g+c, b, ?_, ?_⟩
  · intro E hE he
    change Δ W.δ E (x.pool ⊓ D) ≤ g+c
    rw [Δ_inf]
    exact add_le_add (h' E hE he) (h _ (hE.inf hx.pool.globalize) inf_le_right)
  · intro i E hE
    rw [← add_assoc, add_right_comm]
    exact add_le_add (k i E hE) le_rfl

section Sum

variable {ι : Type*}

lemma budget_sum (I : Finset ι) (x : ι → Deal W) :
    (∑ i ∈ I, x i).budget = ∑ i ∈ I, (x i).budget :=
  map_sum (⟨⟨budget,budget_zero⟩,budget_add⟩ : Deal W →+ ℝ) x I

lemma ask_sum (I : Finset ι) (x : ι → Deal W) (j) (m) :
    (∑ i ∈ I, x i).ask j m ↔ ∀ i ∈ I, (x i).ask j m := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => simp [h,ih]

lemma pool_sum (I : Finset ι) (x : ι → Deal W) (m) :
    (∑ i ∈ I, x i).pool m ↔ ∀ i ∈ I, (x i).pool m := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => simp [h,ih]

lemma Good.sum [Market W] {I : Finset ι} {x : ι → Deal W}
    (h : ∀ i ∈ I, (x i).Good s) : (∑ i ∈ I, x i).Good s := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Good.zero
  | insert _ _ hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi]
    exact h.1.add (ih h.2)

end Sum

/-! ## Growing an allocation -/

structure Step (x : Deal W) (s t : Set ℕ) (loss : ℝ) : Prop where
  st : s ⊆ t
  good : x.Good t
  earn : x.Earn (t \ s) loss

namespace Step

variable {a b : ℝ} {u : Set ℕ}

lemma mono (hx : Step x s t a) (htu : t ⊆ u) : Step x s u a :=
  ⟨hx.st.trans htu, hx.good.mono htu,
    hx.earn.mono (Set.sdiff_subset_sdiff_left htu)⟩

lemma weaken (hx : Step x s t a) (hab : a ≤ b) : Step x s t b :=
  ⟨hx.st, hx.good, hx.earn.weaken hab⟩

lemma zero [Market W] (h : s ⊆ t) : Step (0 : Deal W) s t 0 :=
  ⟨h,Good.zero,Earn.zero⟩

lemma add [Market W] (hx : Step x s t a) (hy : Step y t u b) :
    Step (x+y) s u (a+b) :=
  ⟨hx.st.trans hy.st, (hx.good.mono hy.st).add hy.good,
    (hx.earn.add hy.earn (hx.good.pool.mono (fun _ ht h => h.2 ht))).mono
      (Set.union_subset (Set.sdiff_subset_sdiff_left hy.st)
        (Set.sdiff_subset_sdiff_right hx.st))⟩

end Step
end Deal

/-! ## Allocations -/

structure Space (s t : Set ℕ) : Prop where
  st : s ⊆ t
  inf : (t \ s).Infinite

variable {s t : Set ℕ}

lemma split_many (hs : s.Infinite) (ι : Type*) [Countable ι] :
    ∃ v : ι → Set ℕ, (∀ i, v i ⊆ s) ∧ (∀ i, (v i).Infinite) ∧
      Pairwise (fun i j => Disjoint (v i) (v j)) := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat (ι × ℕ)
  have : Infinite s := hs.to_subtype
  let g (z : ι × ℕ) := ((Infinite.natEmbedding s (f z)).val)
  have hg : Function.Injective g := Subtype.val_injective.comp
    ((Infinite.natEmbedding s).injective.comp hf)
  refine ⟨fun i => Set.range (fun n => g (i,n)), fun i => ?_, fun i => ?_, ?_⟩
  · rintro _ ⟨n,rfl⟩
    exact Subtype.property _
  · exact Set.infinite_range_of_injective (fun _ _ e => (Prod.mk.inj (hg e)).2)
  · intro i j h
    rw [Set.disjoint_left]
    rintro _ ⟨_,rfl⟩ ⟨_,e⟩
    exact h (Prod.mk.inj (hg e)).1.symm

lemma split_two (hs : s.Infinite) :
    ∃ u v : Set ℕ, u ∪ v = s ∧ Disjoint u v ∧ u.Infinite ∧ v.Infinite := by
  obtain ⟨w,hw,hi,hd⟩ := split_many hs Bool
  exact ⟨w true,s \ w true,Set.union_sdiff_cancel (hw true),disjoint_sdiff_self_right,
    hi true, (hi false).mono
      (fun _ h => ⟨hw false h, Set.disjoint_left.mp (hd (by decide)) h⟩)⟩

lemma Space.half (h : Space s t) : ∃ u, Space s u ∧ Space u t := by
  obtain ⟨u,v,e,d,hu,hv⟩ := split_two h.inf
  have hu' : u ⊆ t \ s := e ▸ Set.subset_union_left
  have hv' : v ⊆ t \ s := e ▸ Set.subset_union_right
  exact ⟨s ∪ u, ⟨Set.subset_union_left, hu.mono (fun _ i => ⟨.inr i, (hu' i).2⟩)⟩,
    ⟨Set.union_subset h.st (hu'.trans Set.sdiff_subset), hv.mono
      (fun _ i => ⟨(hv' i).1, fun hi => hi.elim (hv' i).2 (Set.disjoint_left.mp d.symm i)⟩)⟩⟩

/-- Run independent earning jobs in parallel, all accessing the initial
keys `s`. Each job can be asked to run in an intermediate allocation.
Postcondition `P` arbitrary, on the chosen deal; typically asserts
existence of a suitable output on `t`. -/
lemma parallel [Market W] {ι : Type*} (h : Space s t) (I : Finset ι)
    (P : ι → Deal W → Prop) (loss : ι → ℝ)
    (jobs : ∀ i ∈ I, ∀ u, Space s u → u ⊆ t →
      ∃ d, d.Step s u (loss i) ∧ P i d) :
    ∃ d : ι → Deal W,
      (∑ i ∈ I, d i).Step s t (∑ i ∈ I, loss i) ∧ (∀ i ∈ I, P i (d i)) := by
  classical
  induction I using Finset.induction_on generalizing t with
  | empty =>
    refine ⟨0, ?_, by simp⟩
    rw [Finset.sum_empty, Finset.sum_empty]
    exact Deal.Step.zero h.st
  | insert i I hi ih =>
    obtain ⟨u,v,e,d,hu,hv⟩ := split_two h.inf
    have hu' : u ⊆ t \ s := e ▸ Set.subset_union_left
    have hv' : v ⊆ t \ s := e ▸ Set.subset_union_right
    have eq (u) (hu : u ⊆ t \ s) : (s ∪ u) \ s = u := by
      ext a
      constructor
      · intro h
        exact h.1.resolve_left h.2
      exact fun ha => ⟨.inr ha, (hu ha).2⟩

    have ut := Set.union_subset h.st (hu'.trans Set.sdiff_subset)
    have vt := Set.union_subset h.st (hv'.trans Set.sdiff_subset)
    obtain ⟨x,hx,px⟩ := jobs i (Finset.mem_insert_self ..) (s ∪ u)
      ⟨Set.subset_union_left, by rw [eq u hu']; exact hu⟩ ut
    obtain ⟨y,hy,py⟩ := ih (t := s ∪ v)
      ⟨Set.subset_union_left, by rw [eq v hv']; exact hv⟩
      (fun j hj z hz hz' => jobs j (Finset.mem_insert_of_mem hj) z hz (hz'.trans vt))
    let z := Function.update y i x
    have zi : z i = x := Function.update_self ..
    have zj (j) (hj : j ∈ I) : z j = y j := Function.update_of_ne
      (show j ≠ i from fun he => hi (he ▸ hj)) _ _
    simp only [Finset.forall_mem_insert]
    refine ⟨z, ?_, by rw [zi]; exact px, fun j hj => by rw [zj _ hj]; exact py j hj⟩
    rw [Finset.sum_insert hi,Finset.sum_insert hi,zi,Finset.sum_congr rfl zj]
    refine ⟨h.st,(hx.good.mono ut).add (hy.good.mono vt), ?_⟩
    have ex := hx.earn; rw [eq u hu'] at ex
    have ey := hy.earn; rw [eq v hv'] at ey
    rw [← e]
    exact ex.add ey (hx.good.pool.mono (Set.union_subset
      (fun _ i j => (hv' j).2 i) d.le_compl_right))

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
