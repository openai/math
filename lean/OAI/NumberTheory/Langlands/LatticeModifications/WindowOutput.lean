module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesBook
public import OAI.NumberTheory.Langlands.LatticeModifications.Offer

/-!
# Comparing numeric costs to pressure on the sky

We shadow the prices from below on each point and take
a directed rank limit (if bounded) to cover all offers.
This handles pressure lower bounds without needing the sky
domain to be open. For upper bounds, simply test that each
roll's shadow is within the sky price.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter
open scoped Ac Topology
universe u

variable {I : Type u} {U : UFrame I}
  {X : I → Type*} {t : ℕ → Set (Σ i, X i)}
  {f : (Σ i, X i) → ℝ}

def rollTab (f : (Σ i, X i) → ℝ) (a : ∀ i, Finset (X i)) :=
  {x : Σ i, X i | x.2 ∈ a x.1}.indicator f

def TierTop (U : UFrame I) (t : ℕ → Set (Σ i, X i))
    (f : (Σ i, X i) → ℝ) : Prop :=
  ∀ n, ∃ H, ∀ᶠ x in U.sites X, x ∈ t n → f x ≤ H

namespace Capsule

variable [GenericKit.{0}] [Serre.Available.{u}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {c : Capsule C X} (hv : c.Valid U) (v : Viewport U)

local notation "B" => (c.book hv v)

omit [Serre.Available] in
lemma sum_load (i) (a : Finset (X i)) :
    ∑ x ∈ a, (B).load i x = a.card * c.mass i / c.unit i := by
  change (∑ _ ∈ a, c.mass i / c.unit i) = _
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

lemma files_roll {a} (ht : TierTop U t f)
    (ha : a ∈ rolls U c.mass c.unit t) : (B).book.Files (rollTab f a) := by
  obtain ⟨n, K, ha⟩ := ha
  constructor
  · obtain ⟨h,gh⟩ := ht n
    refine ⟨max h 0, UFrame.eventually_sites.mpr ?_⟩
    filter_upwards [ha, UFrame.eventually_sites.mp gh] with i hi g x
    by_cases hx : x ∈ a i
    · simp only [rollTab, Set.indicator_of_mem (show (⟨i,x⟩ : Σ i, X i) ∈
        {x : Σ i, X i | x.2 ∈ a x.1} from hx)]
      exact le_max_of_le_left (g x (hi.1 _ hx))
    · simp [rollTab,hx]
  · refine ⟨K,?_⟩
    filter_upwards [ha] with i hi
    refine ⟨a i,fun x h => ?_,?_⟩
    · by_contra hn
      simp [rollTab,hn] at h
    rw [sum_load, div_le_iff₀ (c.unit_pos i)]
    exact hi.2

lemma tendsto_roll {a} (ht : TierTop U t f)
    (ha : a ∈ rolls U c.mass c.unit t) :
    Tendsto (c.cost v f a) U.f (𝓝 (rk ((B).book.take (rollTab f a)))) := by
  refine ((B).shows_take (files_roll hv v ht ha)).tendsto.congr (fun i => ?_)
  have h : (B).basket (rollTab f a) i =
      (a i).sup (fun x => (B).item i x (f ⟨i,x⟩)) := by
    rw [SaleBook.basket_eq _ _ (a i)]
    · exact Finset.sup_congr rfl fun x hx => by simp [rollTab,hx]
    · intro x hx
      by_contra hn
      simp [rollTab,hn] at hx
  rw [h]
  rfl

omit [Serre.Available] in
lemma exists_roll {s : Set (Σ i, X i)} {n} (hs : s ⊆ t n) (w : (B).Writes s) :
    ∃ a ∈ rolls U c.mass c.unit t,
      ∀ᶠ x in U.sites X, x.2 ∈ a x.1 ↔ x ∈ s := by
  classical
  obtain ⟨k,hk⟩ := w
  obtain ⟨d,hd,h⟩ := eventually_iff_exists_mem.mp hk
  choose! l h1 h2 using h
  let a i := (l i).filter fun x => ⟨i,x⟩ ∈ s
  refine ⟨a,⟨n,k,?_⟩,UFrame.eventually_sites.mpr ?_⟩
  · filter_upwards [hd] with i hi
    refine ⟨fun x hx => hs (Finset.mem_filter.mp hx).2,?_⟩
    have z := h2 i hi
    rw [sum_load, div_le_iff₀ (c.unit_pos i)] at z
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (c.mass_pos i).le) z
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  · filter_upwards [hd] with i hi x
    rw [show a i = _ from rfl, Finset.mem_filter]
    exact and_iff_right_iff_imp.mpr (h1 i hi x)

variable {D : Set (U.Sky X)} {h : U.Sky X → ℝ}

lemma covers_roll (ht : TierTop U t f)
    (hd : D ⊆ ⋃ n, U.sees (t n))
    (hh : ∀ x ∈ D, ∀ d < h x, ∀ᶠ y in x.f, d ≤ f y)
    {z} (hz : ∀ a ∈ rolls U c.mass c.unit t, (B).book.take (rollTab f a) ≤ z) :
    (B).book.surface.Covers z D h := by
  intro x hx d dh
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (hd hx)
  refine ⟨(t n) ∩ {y | d ≤ f y}, Filter.inter_mem hn (hh x hx d dh), ?_⟩
  intro s hs st
  obtain ⟨a,ha,ae⟩ := exists_roll hv v (st.trans Set.inter_subset_left) hs
  refine le_trans (OrderSheet.Files.take_mono ((B).book.files_tab hs d) (files_roll hv v ht ha) ?_)
    (hz _ ha)
  filter_upwards [ae] with y hy
  by_cases h : y ∈ s
  · simpa [rollTab, h, hy.mpr h] using fun (_ : 0 < d) => (st h).2
  · simp [h]

lemma exists_roll_gt_of [U.CI] (ht : TierTop U t f)
    {R} (hs : R ⊆ rolls U c.mass c.unit t) (hne : R.Nonempty)
    (dir : DirectedOn (· ≤ ·) R)
    (hc : ∀ z, (∀ a ∈ R, (B).book.take (rollTab f a) ≤ z) → (B).book.surface.Covers z D h)
    {b} (hgt : b < rk ((B).book.surface.env D h)) :
    ∃ a ∈ R, b < rk ((B).book.take (rollTab f a)) := by
  classical
  by_contra! small
  let T := fun a => (B).book.take (rollTab f a)
  have inc : MonotoneOn T R := by
    intro a ha q hq le
    apply OrderSheet.Files.take_mono (files_roll hv v ht (hs ha)) (files_roll hv v ht (hs hq))
    refine .of_forall fun y => ?_
    by_cases h : y.2 ∈ a y.1
    · simp [rollTab,h,le y.1 h]
    · simp [rollTab,h]
  obtain ⟨z,hz,approx⟩ := directed_rank_limit (T '' R)
    (hne.image _)
    (by
      rintro _ ⟨a,ha,rfl⟩ _ ⟨q,hq,rfl⟩
      obtain ⟨k,hk,ka,kq⟩ := dir a ha q hq
      exact ⟨_,Set.mem_image_of_mem _ hk,inc ha hk ka,inc hq hk kq⟩)
    (b := b) (by rintro _ ⟨a,ha,rfl⟩; exact small a ha)
    isClosed_univ.isComplete (Set.subset_univ _)
  have bz : b < rk z := by
    refine hgt.trans_le (rk_mono ?_)
    unfold Surface.env
    split
    · rename_i ex
      exact ex.choose_spec.le (hc z
        (fun a ha => hz (Set.mem_image_of_mem _ ha)))
    · exact bot_le
  obtain ⟨_,⟨a,ha,rfl⟩,lt⟩ := approx _ (sub_pos.mpr bz)
  rw [gap_eq, sup_eq_left.mpr (hz (Set.mem_image_of_mem T ha)), sub_lt_sub_iff_left] at lt
  exact (small a ha).not_gt lt

lemma exists_roll_gt [U.CI] (ht : TierTop U t f) (mon : Monotone t)
    (hd : D ⊆ ⋃ n, U.sees (t n))
    (hh : ∀ x ∈ D, ∀ d < h x, ∀ᶠ y in x.f, d ≤ f y)
    {b} (hgt : b < rk ((B).book.surface.env D h)) :
    ∃ a ∈ rolls U c.mass c.unit t, b < rk ((B).book.take (rollTab f a)) := by
  classical
  refine exists_roll_gt_of hv v ht Set.Subset.rfl ⟨_,rolls.empty⟩ ?_
    (fun _ => covers_roll hv v ht hd hh) hgt
  exact fun _ ha _ hb => ⟨_,rolls.union mon c.mass_pos ha hb,
    fun _ => Finset.subset_union_left,fun _ => Finset.subset_union_right⟩

lemma windowLower [U.CI] (vw : ∀ i, v.width i = 1)
    {t : ℕ → ∀ i, X i → Prop} (ht : Monotone t)
    (hd : D ⊆ ⋃ n, U.sees {x | t n x.1 x.2}) {r}
    (h : r ≤ rk ((B).book.surface.env D (fun _ => 1))) :
    c.WindowLower U t r := by
  refine c.windowLower_of_cost v vw ?_
  intro δ hδ
  let t' : ℕ → Set (Σ i, X i) := fun n => {x | t n x.1 x.2}
  have tt : TierTop U t' (fun _ => 1) := fun _ => ⟨1,.of_forall fun _ _ => le_rfl⟩
  obtain ⟨a,ha,gt⟩ := exists_roll_gt hv v tt (fun _ _ mn x => ht mn _ _) hd
    (h := fun _ => 1) (fun x _ _ lt => .of_forall fun _ => lt.le)
    ((sub_lt_self r hδ).trans_le h)
  exact ⟨a,ha,(tendsto_roll hv v tt ha).eventually (le_mem_nhds gt)⟩

end Capsule

def roof (U : UFrame I) (t : ℕ → Set (Σ i, X i)) := ⋃ n, U.sees (t n)

structure Shadows (U : UFrame I) (t : ℕ → Set (Σ i, X i))
    (f : (Σ i, X i) → ℝ) (h : U.Sky X → ℝ) : Prop where
  top : TierTop U t f
  tendsto : ∀ x ∈ roof U t, Tendsto f x.f (𝓝 (h x))

namespace Shadows

variable {h : U.Sky X → ℝ} (hh : Shadows U t f h)
include hh

omit hh in
lemma const (c : ℝ) : Shadows U t (fun _ => c) (fun _ => c) :=
  ⟨fun _ => ⟨_,.of_forall fun _ _ => le_rfl⟩,fun _ _ => tendsto_const_nhds⟩

lemma max {g : (Σ i, X i) → ℝ} {k} (hg : Shadows U t g k) :
    Shadows U t (fun x => max (f x) (g x)) (fun x => max (h x) (k x)) := by
  refine ⟨fun n => ?_,fun x hx => (hh.tendsto x hx).max (hg.tendsto x hx)⟩
  obtain ⟨b,hb⟩ := hh.top n
  obtain ⟨c,hc⟩ := hg.top n
  refine ⟨Max.max b c,?_⟩
  filter_upwards [hb,hc] with x hx gx a
  exact max_le_max (hx a) (gx a)

lemma sub (c : ℝ) : Shadows U t (fun x => f x - c) (fun x => h x - c) := by
  refine ⟨fun n => ?_,fun x hx => (hh.tendsto x hx).sub_const c⟩
  obtain ⟨b,hb⟩ := hh.top n
  exact ⟨b - c,hb.mono fun _ hx a => sub_le_sub (hx a) le_rfl⟩

lemma within {mass unit} {a} (ha : a ∈ rolls U mass unit t) :
    OrderSheet.Within (roof U t) h (rollTab f a) := by
  obtain ⟨n,k,ha⟩ := ha
  intro x c hc he
  have ae : ∀ᶠ y in U.sites X, y.2 ∈ a y.1 → y ∈ t n :=
    UFrame.eventually_sites.mpr (ha.mono fun _ hy => hy.1)
  have hboth : ∀ᶠ y in x.f, y ∈ t n ∧ c ≤ f y := by
    change ∀ᶠ y in x.f, c ≤ rollTab f a y at he
    filter_upwards [he,ae.filter_mono x.le_sites] with y hy g
    by_cases h : y.2 ∈ a y.1
    · exact ⟨g h,by simpa [rollTab,h] using hy⟩
    · simp [rollTab,h,hc.not_ge] at hy
  have hx : x ∈ roof U t := Set.mem_iUnion.mpr ⟨n,hboth.mono fun _ hy => hy.1⟩
  exact ⟨hx,ge_of_tendsto (hh.tendsto x hx) (hboth.mono fun _ hy => hy.2)⟩

variable [GenericKit.{0}] [Serre.Available.{u}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {c : Capsule C X} {hv : c.Valid U} {v : Viewport U}

local notation "B" => (c.book hv v)

lemma take_le {a} (ha : a ∈ rolls U c.mass c.unit t)
    {z} (hz : (B).book.surface.Covers z (roof U t) h) :
    (B).book.take (rollTab f a) ≤ z :=
  OrderSheet.covers_take hz (Capsule.files_roll hv v hh.top ha) (hh.within ha)

omit hh in
lemma exists_mark (mon : Monotone t) {s : Set (Σ i, X i)}
    (hs : U.sees s ⊆ roof U t)
    (w : (B).book.writes s) :
    ∃ a ∈ rolls U c.mass c.unit t, ∀ᶠ x in U.sites X, x ∈ s → x.2 ∈ a x.1 := by
  obtain ⟨n,hn⟩ := (U.isClopen_sees s).isClosed.isCompact.elim_directed_cover
    _ (fun i => (U.isClopen_sees (t i)).isOpen) hs
    (fun i j => ⟨Max.max i j, U.sees_mono (mon (le_max_left ..)), U.sees_mono (mon (le_max_right ..))⟩)
  obtain ⟨a,ha,ae⟩ := Capsule.exists_roll hv v (t := t) (n := n)
    (s := s ∩ t n) Set.inter_subset_right (OrderSheet.writes.subset w Set.inter_subset_left)
  refine ⟨a,ha,?_⟩
  filter_upwards [ae, UFrame.sees_subset.mp hn] with x hx st g
  exact hx.mpr ⟨g,st g⟩

lemma tab_le {s : Set (Σ i, X i)} {d : ℝ}
    (hs : ∀ x ∈ U.sees s, x ∈ roof U t ∧ d ≤ h x)
    (w : (B).book.writes s)
    {a} (ha : a ∈ rolls U c.mass c.unit t)
    (ae : ∀ᶠ x in U.sites X, x ∈ s → x.2 ∈ a x.1) :
    (B).book.take (s.indicator fun _ => d) ≤ (B).book.take (rollTab f a) := by
  apply ((B).book.files_tab w d).le_of_sub
  intro ε hε
  apply OrderSheet.Files.take_mono (((B).book.files_tab w d).sub hε.le)
    (Capsule.files_roll hv v hh.top ha)
  have sub : U.sees s ⊆ U.sees {x | d - ε ≤ f x} := by
    intro x hx
    obtain ⟨hx,le⟩ := hs x hx
    exact (hh.tendsto x hx).eventually (le_mem_nhds ((sub_lt_self d hε).trans_le le))
  filter_upwards [ae,UFrame.sees_subset.mp sub] with x hx st
  by_cases h : x ∈ s
  · simpa [rollTab,h,hx h] using (fun (_ : 0 < d - ε) => show d - ε ≤ f x from st h)
  · simpa [h] using (fun (z : ε < 0) => (hε.not_gt z).elim)

end Shadows
end OAI.NumberTheory.Langlands.LatticeModifications
