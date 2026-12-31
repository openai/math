module

public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.OrderPrice
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesBook

/-!
# Physical pricing

In order to compare gains on two sale books it suffices to quote prices
for finite arrays of samples at the raw scale. Here is the criterion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Insertion

open Filter Set

/-- Joint quote.

At each site we have a menu of prices. If we visit a finite set of
sites, choosing a price pair from each menu, then for old and new bids
the gain on reserve after accounting for prices is no greater than
the gain on source. Up to units and a tolerance. -/
def Invoice {X A B : Type*} [Lattice A] [Ranked A] [OrderBot A]
    [Lattice B] [Ranked B] [OrderBot B] (source : X → ℝ → A)
    (reserve : X → ℝ → B) (mass : X → ℝ) (H earn tol : ℝ)
    (claim : X → ℝ → ℝ → Prop) : Prop :=
  ∀ (s : Finset X) (l u a b : s → ℝ), (∀ x, claim x.val (l x) (u x)) →
    (∀ x, a x ∈ Icc 0 H) → (∀ x, b x ∈ Icc 0 H) →
    earn * gap
      (Finset.univ.sup fun x : s => reserve x (b x - max (u x) 0))
      (Finset.univ.sup fun x : s => reserve x (a x - max (l x) 0)) ≤
      gap (Finset.univ.sup fun x : s => source x (b x))
        (Finset.univ.sup fun x : s => source x (a x)) +
      tol * ∑ x ∈ s, mass x

open scoped Ac Topology

universe u v
variable {I : Type u} {U : UFrame I} {S T : Sound U}
  {C : I → Ac.{v}} [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, Tau (C i)]
  {X Y : ∀ i, C i} {Z : I → Type*}
  {P : SaleBook S X Z} {Q : SaleBook T Y Z} {H : ℝ}

/-- Assemble a comparison of four baskets from pricing on the active
sites. It is safe to use any prices offered there. -/
private lemma receipt {i : I} {e t : ℝ} {claim : Z i → ℝ → ℝ → Prop}
    (pay : Invoice (P.item i) (Q.item i) (Q.mass i) H e t claim) (he : 0 ≤ e)
    (p₀ p₁ q₀ q₁ : (Σ i, Z i) → ℝ)
    (s : Finset (Z i)) (pos : ∀ x, x ∈ s ↔ 0 < p₀ ⟨i,x⟩ ∨ 0 < p₁ ⟨i,x⟩)
    (h : ∀ x, Handles (claim x) (p₀ ⟨i,x⟩) (p₁ ⟨i,x⟩) (q₀ ⟨i,x⟩) (q₁ ⟨i,x⟩))
    (p0 : ∀ x, p₀ ⟨i,x⟩ ∈ Icc 0 H) (p1 : ∀ x, p₁ ⟨i,x⟩ ∈ Icc 0 H)
    (q0 : ∀ x, q₀ ⟨i,x⟩ ∈ Icc 0 H)
    (mono : ∀ x a b, a ≤ b → b ≤ H → Q.item i x a ≤ Q.item i x b)
    (q0l : ∀ y, Q.basket q₀ i ≤ y ↔
      ∀ x, Q.item i x (q₀ ⟨i,x⟩) ≤ y)
    (q1l : ∀ y, Q.basket q₁ i ≤ y ↔
      ∀ x, Q.item i x (q₁ ⟨i,x⟩) ≤ y) :
    e * gap (Q.basket q₁ i) (Q.basket q₀ i) ≤
      gap (P.basket p₁ i) (P.basket p₀ i) + t * ∑ x ∈ s, Q.mass i x := by
  choose l u c lo hi using fun x : s =>
    (h x).resolve_left (by rintro ⟨m,n,-⟩; simpa [m,n] using (pos _).mp x.prop)
  have peq (p : (Σ i, Z i) → ℝ) (a : ∀ x, 0 < p ⟨i,x⟩ → x ∈ s) :
      P.basket p i = Finset.univ.sup (fun x : s => P.item i x (p ⟨i,x⟩)) := by
    rw [P.basket_eq p s a]
    apply eq_of_forall_ge_iff
    intro y
    simp [Subtype.forall]
  rw [peq p₀ (fun _ h => (pos _).mpr (.inl h)), peq p₁ (fun _ h => (pos _).mpr (.inr h))]
  apply le_trans _ (pay s l u (fun x => p₀ ⟨i,x⟩) (fun x => p₁ ⟨i,x⟩) c
    (fun x => p0 x) (fun x => p1 x))
  apply mul_le_mul_of_nonneg_left _ he
  apply le_trans _ (gap_anti_right (z := Q.basket q₀ i) ?_ _)
  · rw [gap_eq, gap_eq]
    refine sub_le_sub (rk_mono (sup_le ((q1l _).mpr fun x => ?_) le_sup_right)) le_rfl
    rcases le_or_gt (q₁ ⟨i,x⟩) (q₀ ⟨i,x⟩) with k|k
    · exact le_sup_of_le_right ((mono x _ _ k (q0 x).2).trans ((q0l _).mp le_rfl x))
    · have xs : x ∈ s := by
        obtain ⟨l',u',_,_,z⟩ := (h x).resolve_left (fun p => k.not_ge p.2.2)
        have g := z.resolve_left k.not_ge
        exact (pos _).mpr (.inr ((q0 x).1.trans_lt (k.trans_le
          ((le_add_of_nonneg_right (le_max_right ..)).trans g))))
      apply le_sup_of_le_left
      refine Finset.le_sup_of_le (Finset.mem_univ (⟨x,xs⟩ : s)) ?_
      exact mono x _ _ (le_sub_iff_add_le.mpr ((hi ⟨x,xs⟩).resolve_left k.not_ge))
        ((sub_le_self _ (le_max_right ..)).trans (p1 x).2)
  · refine Finset.sup_le fun x _ => le_trans ?_ ((q0l _).mp le_rfl x)
    exact mono x _ _ (lo x) (q0 x).2

private lemma writes_bound {s : Set (Σ i, Z i)} (h : Q.Writes s) :
    ∃ c : ℝ, ∀ᶠ i in U.f, ∃ v : Finset (Z i),
      (∀ x, x ∈ v ↔ ⟨i,x⟩ ∈ s) ∧ ∑ x ∈ v, Q.mass i x ≤ c * T.unit i := by
  classical
  obtain ⟨c,h⟩ := h
  use c
  filter_upwards [h] with i hi
  obtain ⟨w,y,b⟩ := hi
  refine ⟨w.filter (fun x => ⟨i,x⟩ ∈ s), ?_, ?_⟩
  · intro x
    rw [Finset.mem_filter, and_iff_right_iff_imp]
    exact y x
  · rw [← div_le_iff₀ (T.unit_pos i), div_eq_mul_inv, Finset.sum_mul]
    simp only [← div_eq_mul_inv]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset ..) (fun _ _ _ => (Q.load_pos ..).le)) b

/-- A guarantee by arbitrarily accurate raw invoices. -/
structure Quote (P : SaleBook S X Z) (Q : SaleBook T Y Z) (H : ℝ)
    (claim : (Σ i, Z i) → ℝ → ℝ → Prop) : Prop where
  same : P.Writes = Q.Writes
  invoices (δ : ℝ) : 0 < δ → δ < 1 → ∀ᶠ i in U.f,
    Invoice (P.item i) (Q.item i) (Q.mass i) H
      ((1-δ) * (S.scale i / T.scale i))
      (δ * (S.scale i / T.unit i))
      (fun x => claim ⟨i,x⟩)

private lemma scale_le {p q s t u m c δ : ℝ}
    (hs : 0 < s) (hu : 0 < u) (hd : 0 < δ)
    (hm : m ≤ c * u) (h : (1-δ) * (s / t) * q ≤ p + δ * (s/u) * m) :
    (1-δ) * (q/t) ≤ p/s + δ * c := by
  apply le_of_mul_le_mul_left _ hs
  rw [show s * ((1-δ) * (q/t)) = (1-δ) * (s/t) * q from by ring]
  apply h.trans
  rw [mul_add, mul_div_cancel₀ _ hs.ne']
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_)
  rw [mul_comm c u, ← mul_assoc _ u c, mul_assoc δ, div_mul_cancel₀ s hu.ne',
      mul_comm δ s, mul_assoc]

variable {claim : (Σ i, Z i) → ℝ → ℝ → Prop} [Serre.Available.{max u v}]

lemma Quote.pages (quote' : Quote P Q H claim) : PaysPages P.book Q.book H claim := by
  refine ⟨quote'.same, ?_⟩
  intro p₀ p₁ q₀ q₁ P₀ P₁ Q₀ Q₁ h
  have f := (P.shows_take P₁.files).gap (P.shows_take P₀.files)
  have g := (Q.shows_take Q₁.files).gap (Q.shows_take Q₀.files)
  have w : Q.Writes ({x | 0 < p₀ x} ∪ {x | 0 < p₁ x}) := by
    rw [← quote'.same]
    exact P₀.pos.union P₁.pos
  obtain ⟨c,v⟩ := writes_bound w
  let p := gap (P.book.take p₁) (P.book.take p₀)
  let q := gap (Q.book.take q₁) (Q.book.take q₀)
  have t := nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0)
  have d : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id'.mpr t
  suffices (1-0) * q ≤ p + 0 * c by simpa only [sub_zero,one_mul,zero_mul,add_zero] using this
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub d).mul tendsto_const_nhds)
    (tendsto_const_nhds.add (d.mul tendsto_const_nhds))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
  apply le_of_tendsto_of_tendsto (g.const_mul (1-δ)) (f.add_const (δ*c))
  filter_upwards [quote'.invoices δ hδ.1 hδ.2, UFrame.eventually_sites.mp h, v,
      Q.item_mono H, Q.basket_le_iff q₀ Q₀.pos, Q.basket_le_iff q₁ Q₁.pos] with i pay hs v mono o n
  obtain ⟨s,pos,b⟩ := v
  exact scale_le (S.scale_pos i) (T.unit_pos i) hδ.1 b
    (receipt pay (mul_nonneg (sub_nonneg.mpr hδ.2.le)
      (div_pos (S.scale_pos _) (T.scale_pos _)).le) _ _ _ _ s pos hs
      (fun _ => P₀.bound _) (fun _ => P₁.bound _) (fun _ => Q₀.bound _) mono o n)

lemma Quote.pricing [U.CI] {D : Set (U.Sky Z)} {low high : U.Sky Z → ℝ}
    (q : Quote P Q H claim) (h : 0 ≤ H)
    (c : LocalPrices claim D H low high) :
    Pricing P.book.surface Q.book.surface D H low high :=
  q.pages.pricing h c

end OAI.NumberTheory.Langlands.LatticeModifications.Insertion
