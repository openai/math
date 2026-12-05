module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Convex.GaugeRescale

namespace OAI

set_option autoImplicit false

public section

namespace Yamabe.Surgery.EulerCharacteristic

open Set Function Metric Topology TopologicalSpace

variable {X Y E F : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set X} {t : Set Y} {e e' : ℤ}

/-- Characteristic map for an attachment: continuous on the closed unit disk,
interior fibers singleton within that disk. -/
structure Cell (f : E → X) : Prop where
  cont : ContinuousOn f (closedBall 0 1)
  fiber : ∀ ⦃x⦄, x ∈ ball 0 1 → ∀ ⦃y⦄, y ∈ closedBall 0 1 → f x = f y → x = y

/-- Finite attachment predicate. In applications we are given closed subsets
`A ⊆ B` with `s = B ∖ A`; `EulerValuation s e` says the extension attaches cells with
alternating count `e`. At a union node the first set is attached first; the
separation from its closure ensures the intermediate stage is closed. At a
cell leaf the closure is exactly the image of the closed disk (in a Hausdorff
target), so boundary points land in the prior stage.

Defining the certificate independently of the prior stage is useful when
forming products and transporting to a quotient. -/
inductive EulerValuation {X : Type} [TopologicalSpace X] : Set X → ℤ → Prop where
  | empty : EulerValuation ∅ 0
  | union {s t : Set X} {e e' : ℤ} :
      EulerValuation s e → EulerValuation t e' → Disjoint (closure s) t → EulerValuation (s ∪ t) (e + e')
  | cell {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {f : E → X} (hf : Cell f) :
      EulerValuation (f '' ball 0 1) ((-1) ^ Module.finrank ℝ E)

namespace Cell

variable {f : E → X} (hf : Cell f)
include hf

lemma closure_eq [T2Space X] [FiniteDimensional ℝ E] :
    closure (f '' ball 0 1) = f '' closedBall 0 1 := by
  let := FiniteDimensional.proper_real E
  refine le_antisymm (closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall ..).image_of_continuousOn hf.cont).isClosed) ?_
  rw [← closure_ball _ one_ne_zero]
  apply ContinuousOn.image_closure
  rw [closure_ball _ one_ne_zero]
  exact hf.cont

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma prodMap {g : F → Y} (hg : Cell g) : Cell (Prod.map f g) := by
  have ho : ball (0 : E × F) 1 = ball 0 1 ×ˢ ball 0 1 :=
    (ball_prod_same ..).symm
  have hc : closedBall (0 : E × F) 1 = closedBall 0 1 ×ˢ closedBall 0 1 :=
    (closedBall_prod_same ..).symm
  constructor
  · rw [hc]
    exact hf.cont.prodMap hg.cont
  rw [ho, hc]
  intro x hx y hy hxy
  exact Prod.ext (hf.fiber hx.1 hy.1 (congr_arg Prod.fst hxy))
    (hg.fiber hx.2 hy.2 (congr_arg Prod.snd hxy))

end Cell

namespace EulerValuation

lemma compact [T2Space X] (hs : EulerValuation s e) : IsCompact (closure s) := by
  induction hs with
  | empty =>
    rw [closure_empty]
    exact isCompact_empty
  | union _ _ _ i j =>
    rw [closure_union]
    exact i.union j
  | @cell E _ _ _ f hf =>
    rw [hf.closure_eq]
    let := FiniteDimensional.proper_real E
    exact (isCompact_closedBall ..).image_of_continuousOn hf.cont

/-- Transport while allowing new identifications on the outside. -/
lemma image [T2Space X] [T2Space Y] (hs : EulerValuation s e)
    {g : X → Y} (hg : ContinuousOn g (closure s))
    (hinj : ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ closure s → g x = g y → x = y) :
    EulerValuation (g '' s) e := by
  induction hs with
  | empty =>
    rw [image_empty]
    exact .empty
  | @union s₁ s₂ _ _ h₁ _ hd i j =>
    rw [image_union]
    have a : closure s₁ ⊆ closure (s₁ ∪ s₂) := closure_mono subset_union_left
    have b : closure s₂ ⊆ closure (s₁ ∪ s₂) := closure_mono subset_union_right
    refine .union
      (i (hg.mono a) (fun _ hx _ hy => hinj (Or.inl hx) (a hy)))
      (j (hg.mono b) (fun _ hx _ hy => hinj (Or.inr hx) (b hy))) ?_
    have c : closure (g '' s₁) ⊆ g '' closure s₁ :=
      closure_minimal (image_mono subset_closure)
        (h₁.compact.image_of_continuousOn (hg.mono a)).isClosed
    rw [disjoint_right]
    rintro _ ⟨x, hx, rfl⟩ h
    obtain ⟨y, hy, hyx⟩ := c h
    obtain rfl := hinj (Or.inr hx) (a hy) hyx.symm
    exact disjoint_left.mp hd hy hx
  | @cell E _ _ _ f hf =>
    rw [hf.closure_eq] at hg hinj
    rw [← image_comp]
    exact .cell ⟨hg.comp hf.cont (mapsTo_image _ _),
      fun _ hx _ hy h => hf.fiber hx hy (hinj ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩ h)⟩

/-- Product of costs, via product cells with the sup norm. -/
lemma prod (hs : EulerValuation s e) (ht : EulerValuation t e') :
    EulerValuation (s ×ˢ t) (e * e') := by
  induction hs with
  | empty =>
    rw [empty_prod, zero_mul]
    exact .empty
  | union _ _ hd i j =>
    rw [union_prod, add_mul]
    refine .union i j ?_
    rw [closure_prod_eq, disjoint_left]
    exact fun _ hx hy => disjoint_left.mp hd hx.1 hy.1
  | @cell E _ _ _ f hf =>
    induction ht with
    | empty =>
      rw [prod_empty, mul_zero]
      exact .empty
    | union _ _ hd i j =>
      rw [prod_union, mul_add]
      refine .union i j ?_
      rw [closure_prod_eq, disjoint_left]
      exact fun _ hx hy => disjoint_left.mp hd hx.2 hy.2
    | @cell F _ _ _ g hg =>
      rw [← prodMap_image_prod, ball_prod_same, ← pow_add, ← Module.finrank_prod]
      exact .cell (hf.prodMap hg)

lemma singleton (x : X) : EulerValuation ({x} : Set X) 1 := by
  have h : Cell (fun _ : Fin 0 → ℝ => x) :=
    ⟨continuousOn_const, fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, pow_zero,
    (nonempty_ball.2 zero_lt_one).image_const] using cell h

/-- For simultaneous attachments. -/
lemma iUnion {ι : Type} [Fintype ι] (s : ι → Set X) (e : ι → ℤ)
    (h : ∀ i, EulerValuation (s i) (e i))
    (hd : Pairwise (fun i j => Disjoint (closure (s i)) (s j))) :
    EulerValuation (⋃ i, s i) (∑ i, e i) := by
  classical
  suffices ∀ F : Finset ι, EulerValuation (⋃ i ∈ F, s i) (∑ i ∈ F, e i) by
    simpa using this Finset.univ
  intro F
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Finset.sum_empty]
    exact .empty
  | @insert i F hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    refine .union (h i) ih ?_
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨j, hjF, hj⟩ := mem_iUnion₂.mp hx'
    exact disjoint_left.mp (hd (show i ≠ j from by rintro rfl; contradiction)) hx hj

end EulerValuation

/-! ## Costs of convex bodies, intervals, tori; the exceptional torus quotient -/

namespace EulerValuation

lemma convex_body [FiniteDimensional ℝ E] {c : Set E} (hc : Convex ℝ c)
    (hn : (interior c).Nonempty) (hb : Bornology.IsBounded c) :
    EulerValuation (interior c) ((-1) ^ Module.finrank ℝ E) := by
  obtain ⟨h, hi, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hn hb
  have h' : Cell ⇑h.symm :=
    ⟨h.symm.continuous.continuousOn, fun _ _ _ _ he => h.symm.injective he⟩
  have t := cell h'
  rwa [← hi, h.image_symm, preimage_image_eq _ h.injective] at t

lemma interval {a b : ℝ} (h : a < b) : EulerValuation (Ioo a b) (-1) := by
  have hn : (interior (Icc a b)).Nonempty := by
    rw [interior_Icc]
    exact nonempty_Ioo.mpr h
  simpa only [interior_Icc, Module.finrank_self, pow_one] using
    convex_body (convex_Icc a b) hn isCompact_Icc.isBounded

local notation "T" => UnitAddCircle

lemma circle : EulerValuation (univ : Set T) 0 := by
  let q : ℝ → T := (↑)
  have cq : Continuous q := AddCircle.continuous_mk' 1
  let p : ℝ := 0 + 1
  have hp : 0 < p := by norm_num [p]
  have inj : ∀ ⦃x⦄, x ∈ Ioo 0 p → ∀ ⦃y⦄, y ∈ closure (Ioo 0 p) →
      q x = q y → x = y := by
    rw [closure_Ioo hp.ne]
    intro x hx y hy he
    rcases lt_or_ge 0 y with h | h
    · exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (Ioo_subset_Ioc_self hx) ⟨h, hy.2⟩).mp he
    · exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (Ioo_subset_Ico_self hx)
        ⟨hy.1, h.trans_lt hp⟩).mp he
  have cover : {q 0} ∪ q '' Ioo 0 p = univ := by
    rw [← image_singleton, ← image_union, singleton_union, Ioo_insert_left hp]
    exact AddCircle.coe_image_Ico_eq 1 0
  rw [← cover]
  refine union (singleton (q 0)) ((interval hp).image cq.continuousOn inj) ?_
  rw [closure_singleton, disjoint_right]
  rintro _ ⟨x, hx, rfl⟩ he
  have h0 : (0 : ℝ) ∈ closure (Ioo 0 p) := by
    rw [closure_Ioo hp.ne]
    exact ⟨le_rfl, hp.le⟩
  exact hx.1.ne' (inj hx h0 he)

lemma torus : EulerValuation (univ : Set (T × T)) 0 := by
  simpa only [univ_prod_univ, zero_mul] using circle.prod circle

lemma param [T2Space X] [T2Space Y] (h : EulerValuation (univ : Set X) e)
    {g : X → Y} (cg : Continuous g) (ig : Injective g) : EulerValuation (range g) e := by
  rw [← image_univ]
  exact h.image cg.continuousOn (fun _ _ _ _ he => ig he)

/-- Compact range parametrized through a quotient model with known cost. -/
lemma quotient_range {Z : Type} [TopologicalSpace Z] [T2Space Y] [T2Space Z] [CompactSpace X]
    (h : EulerValuation (univ : Set Y) e)
    {q : X → Y} (cq : Continuous q) (sq : Surjective q)
    {g : X → Z} (cg : Continuous g) (hf : ∀ x y, q x = q y ↔ g x = g y) :
    EulerValuation (range g) e := by
  have hq : IsQuotientMap q := cq.isClosedMap.isQuotientMap cq sq
  choose r hr using sq
  let i : Y → Z := g ∘ r
  have hi : i ∘ q = g := funext (fun x => (hf _ _).mp (hr _))
  rw [← hi, range_comp, hq.surjective.range_eq, image_univ]
  refine h.param (hq.continuous_iff.mpr (hi.symm ▸ cg)) ?_
  intro x y he
  rw [← hr x, ← hr y]
  exact (hf _ _).mpr he

local notation "half" => (↑((1:ℝ)/2) : T)

private lemma double_eq (x y : T) :
    (2:ℕ) • x = 2 • y ↔ x = y ∨ x = y + half := by
  rw [← sub_eq_zero, ← smul_sub, AddCircle.nsmul_eq_zero_iff (by decide : 0 < 2)]
  constructor
  · rintro ⟨m, hm, he⟩
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · left
      exact sub_eq_zero.mp (by rw [← he]; simp)
    · right
      rw [add_comm, ← sub_eq_iff_eq_add, ← he]
      norm_num
  · rintro (rfl | rfl)
    · exact ⟨0, by decide, by simp⟩
    · exact ⟨1, by decide, by norm_num⟩

/-- Exceptional corner torus, factoring through doubling of the second coordinate. -/
lemma exceptional [T2Space X] {g : T × T → X} (cg : Continuous g)
    (hf : ∀ x y, g x = g y ↔ x = y ∨ x = (y.1, y.2 + half)) :
    EulerValuation (range g) 0 := by
  let q : T × T → T × T := fun x => (x.1, (2:ℕ) • x.2)
  refine torus.quotient_range (q := q) (by unfold q; fun_prop) ?_ cg ?_
  · rintro ⟨u, v⟩
    obtain ⟨w, -, rfl⟩ := AddCircle.eq_coe_Ico v
    exact ⟨(u, ↑(w/2)), Prod.ext rfl (by
      change (2:ℕ) • (↑(w/2) : T) = (↑w : T)
      rw [← AddCircle.coe_nsmul, two_smul, add_halves])⟩
  · rintro ⟨x, x'⟩ ⟨y, y'⟩
    rw [hf]
    simp only [q, Prod.mk.injEq, double_eq, and_or_left]

end EulerValuation
end Yamabe.Surgery.EulerCharacteristic

end

end OAI
