module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Costs
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.LocalPay

/-!
Close the bill: all single-axis local discounts imply tangent-calculus payment.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

open Crystal
variable {ι F : Type} {α : Type*} [Lattice α] [Ranked α] [OrderBot α]
  {D : Chart ι F α} {K : Set (ι → ℝ)}

omit [Ranked α] in
lemma pile_le {l : List (Addr ι F)} {x : α} :
    pile D l ≤ x ↔ ∀ a ∈ l, a.bill D ≤ x := by
  induction l with
  | nil => simp [pile]
  | cons a l ih =>
    change _ ⊔ pile D l ≤ x ↔ _
    simp only [sup_le_iff, ih, List.mem_cons, forall_eq_or_imp]

private lemma self_add (D : Chart ι F α) (K : Set (ι → ℝ)) (a b : (ι → ℝ) → ℝ)
    (h : LocalPay K D D a) (i : LocalPay K D D b) : LocalPay K D D (fun y => a y + b y) :=
  LocalPay.trans h i

variable [Fintype ι]

lemma list_discount {p : ι → ℝ} {w : ℝ} (h : LocalPay K D D (fun y => w + y ⬝ᵥ p))
    (a : Addr ι F) (l : List (Addr ι F)) (hk : ∀ r ∈ a :: l, r.point ∈ K) :
    discount D p w a l ≤ charge D a l := by
  classical
  let τ := {r // r ∈ a :: l}
  let b : τ := ⟨a, by simp⟩
  let t := Finset.univ.filter (fun r : τ => r.val ∈ l)
  have bill (f : Addr ι F → Addr ι F) :
      t.sup (fun r => (f r.val).bill D) = pile D (l.map f) := by
    refine eq_of_forall_ge_iff (fun x => ?_)
    simp only [t, Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      pile_le, List.mem_map]
    constructor
    · rintro le _ ⟨r, hr, rfl⟩
      exact le ⟨r, List.mem_cons_of_mem _ hr⟩ hr
    · exact fun le r hr => le _ ⟨_, hr, rfl⟩
  have bill0 : t.sup (fun r => r.val.bill D) = pile D l := by simpa using bill id
  unfold discount charge
  rw [← bill, ← bill0]
  have q := h (fun r : τ => r.val.score) (fun r => r.val.point)
    (fun r => hk _ r.property) (fun r => r.val.fee) {b} t
  rw [Finset.sup_singleton, Finset.sup_singleton] at q
  exact q

variable [Lowers α] [Preorder F] [Zero F] {δ : F → ℝ} {B : Set (ι → ℝ)}

omit [Fintype ι] in
lemma self_lower (q : Tidy K δ D) {w : ℝ} (hw : 0 ≤ w) : LocalPay K D D (fun _ => w) := by
  intro τ _ s z hz b a c
  have lo (t : Finset τ) : t.sup (fun i => D (s i) (z i) (b i - w)) =
      lower w (t.sup (fun i => D (s i) (z i) (b i))) := by
    classical
    induction t using Finset.induction with
    | empty => simp only [Finset.sup_empty, lower_bot]
    | insert i t _ ih =>
      rw [Finset.sup_insert, Finset.sup_insert, ih, lower_sup, (q.outline _).lowerD (hz _) _ hw]
  rw [lo, lo]
  exact gap_lower_le ..

variable [MetricSpace α] [RankMetric α]

lemma self_close (k : Region K) (q : Tidy K δ D) (sub : B ⊆ K) {c : (ι → ℝ) → ℝ}
    (h : ∀ w > 0, LocalPay B D D (fun y => w + c y)) : LocalPay B D D c := by
  intro τ _ s z hz b a e
  have ht (t : Finset τ) : Tendsto
      (fun w => t.sup (fun i => D (s i) (z i) (b i - (w + c (z i)))))
      (𝓝[>] 0) (𝓝 (t.sup (fun i => D (s i) (z i) (b i - c (z i))))) := by
    classical
    induction t using Finset.induction with
    | empty => simp only [Finset.sup_empty]; exact tendsto_const_nhds
    | insert i t _ ih =>
      simp only [Finset.sup_insert]
      have := RankMetric.topologicalLattice α
      refine Tendsto.sup_nhds ?_ ih
      apply ((continuous_fee k (q.outline _) (sub (hz i))).tendsto _).comp
      have t0 : Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [zero_add] using tendsto_const_nhds (x := b i) |>.sub
        (t0.add_const (c (z i)))
  refine le_of_tendsto (tends_gap (ht a) (ht e)) ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact h w hw s z hz b a e

lemma pays_single (k : GoodCone K) (q : Tidy K δ D) (mag : ℝ) (hm : 1 ≤ mag)
    (h : ∀ {z g}, CardZone mag K z g → Metric.closedBall z g ⊆ K →
      ∀ i : ι, ∀ a > 0, ∀ w > 0,
        LocalPay (Metric.closedBall z g) D D (fun y => w + a * y i)) :
    Pays K D := by
  intro z hz p hp
  obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (k.isOpen.mem_nhds hz)
  have hm' : 0 < mag := one_pos.trans_le hm
  let g := r / mag
  have hg := div_pos hr hm'
  have eg : mag * g = r := mul_div_cancel₀ _ hm'.ne'
  have zone : CardZone mag K z g := ⟨hg, by rw [eg]; exact sub⟩
  have bg : Metric.closedBall z g ⊆ K :=
    (Metric.closedBall_subset_closedBall (div_le_self hr.le hm)).trans sub
  refine ⟨_, Metric.closedBall_mem_nhds z hg, fun w hw => list_discount ?_⟩
  have lone (i : ι) : LocalPay (Metric.closedBall z g) D D (fun y => y i * p i) := by
    rcases (show 0 ≤ p i from hp i).eq_or_lt with e|e
    · simp only [← e, mul_zero]
      exact LocalPay.refl (Metric.closedBall z g) D
    refine self_close (region k) q bg (c := fun y => y i * p i) fun w hw => ?_
    rw [show (fun y => w + y i * p i) = (fun y : ι → ℝ => w + p i * y i) by
      ext y; rw [mul_comm]]
    exact h zone bg i _ e w hw
  have pack (s : Finset ι) : LocalPay (Metric.closedBall z g) D D (fun y => ∑ i ∈ s, y i * p i) := by
    classical
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact LocalPay.refl (Metric.closedBall z g) D
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact self_add D (Metric.closedBall z g) (fun y => y i * p i) (fun y => ∑ i ∈ s, y i * p i)
        (lone i) ih
  intro τ _ s
  exact self_add D (Metric.closedBall z g) (fun _ => w) (fun y => y ⬝ᵥ p)
    (self_lower (q.restrict bg) hw) (pack Finset.univ) s

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
