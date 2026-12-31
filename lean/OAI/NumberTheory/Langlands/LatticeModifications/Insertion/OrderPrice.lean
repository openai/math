module

public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Local
public import OAI.NumberTheory.Langlands.PressureBook

/-!
# Local fees on order sheets

Insertion (§§40, 51 and contact). Use approximation by strict pages
and patching of local claims to transfer a raw-array comparison of
marginal gains to a pricing on the sky surface.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Insertion
open Filter Set OrderSheet

variable {I : Type*} {U : UFrame I} {S : I → Type*}
  {A B : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
  [Lattice B] [Ranked B] [Lowers B] [OrderBot B]

/-- A bounded admissible raw page. -/
structure Page (P : OrderSheet U S A) (H : ℝ) (p : (Σ i, S i) → ℝ) : Prop where
  pos : P.writes {y | 0 < p y}
  bound : ∀ y, p y ∈ Icc 0 H

/-- Two sheets on the same sky compare after payment.

Check by taking two pages on the source (old, new respectively `p₀`,
`p₁`) and two on reserve (`q₀`, `q₁`). If, sitewise, we can claim a
pair of prices so that old after low price is absorbed by `q₀` and
any improvement in `q₁` is delivered by new even at high price, then
the marginal gain in reserve is no larger than that on source. No
site claim needed where both source pages are zero and `q₁` is not
an improvement. -/
structure PaysPages (P : OrderSheet U S A) (Q : OrderSheet U S B) (H : ℝ)
    (claim : (Σ i, S i) → ℝ → ℝ → Prop) : Prop where
  same : P.writes = Q.writes
  gap_le : ∀ ⦃p₀ p₁ q₀ q₁⦄, Page P H p₀ → Page P H p₁ → Page Q H q₀ → Page Q H q₁ →
    (∀ᶠ y in U.sites S, Handles (claim y) (p₀ y) (p₁ y) (q₀ y) (q₁ y)) →
    gap (Q.take q₁) (Q.take q₀) ≤ gap (P.take p₁) (P.take p₀)

variable {P : OrderSheet U S A} {Q : OrderSheet U S B} {p q : (Σ i, S i) → ℝ}
  {D : Set (U.Sky S)} {f : U.Sky S → ℝ} {a : A} {H r : ℝ}

lemma Page.files (e : Page P H p) : P.Files p :=
  ⟨⟨_,.of_forall fun y => (e.bound y).2⟩,e.pos⟩

lemma Tight.within (t : Tight D f p r) (hr : 0 ≤ r) : Within D f p := by
  intro x c hc h
  change ∀ᶠ y in x.f, c ≤ p y at h
  obtain ⟨y,h,e⟩ := (h.and (t x)).exists
  obtain ⟨u,e⟩ := e (hc.trans_le h)
  exact ⟨u,h.trans ((le_add_of_nonneg_right hr).trans e)⟩

lemma Page.pair (e : Page P H p) (d : Page P H q) :
    Page P H (fun y => max (p y) (q y)) :=
  ⟨(e.files.max d.files).pos, fun y =>
    ⟨(e.bound y).1.trans (le_max_left ..), max_le (e.bound y).2 (d.bound y).2⟩⟩

lemma Tight.pair (e : Tight D f p r) (d : Tight D f q r) :
    Tight D f (fun y => max (p y) (q y)) r := by
  intro x
  filter_upwards [e x, d x] with y e d
  rcases le_total (p y) (q y) with h|h
  · rw [max_eq_right h]; exact d
  · rw [max_eq_left h]; exact e

private lemma bid_le (b : Bid P.surface a D f H) {z : A}
    (u : ∀ ⦃p r⦄, Page P H p → 0 < r → Tight D f p r → P.take p ≤ z) :
    a ≤ z := by
  refine b.forms.le ?_
  intro x hx c hc
  rcases le_or_gt c 0 with c0 | c0
  · exact ⟨_, Filter.univ_mem, clear_free c0⟩
  obtain ⟨d,hcd,hd⟩ := exists_between hc
  obtain ⟨s,xs,h⟩ := U.sees_basis ((b.soft.isOpen d (c0.trans hcd).le).mem_nhds ⟨hx,hd⟩)
  refine ⟨s,xs,?_⟩
  intro t w ts
  have cH := hc.le.trans (b.bounded x hx)
  refine u ⟨(P.files_tab w c).pos, ?_⟩ (sub_pos.mpr hcd) ?_
  · intro y
    by_cases hy : y ∈ t
    · rw [indicator_of_mem hy]
      exact ⟨c0.le,cH⟩
    · rw [indicator_of_notMem hy]
      exact ⟨le_rfl,c0.le.trans cH⟩
  · intro x
    by_cases xt : x ∈ U.sees t
    · obtain ⟨m,r⟩ := h (U.sees_mono ts xt)
      filter_upwards [show ∀ᶠ y in x.f, y ∈ t from xt] with y hy
      rw [indicator_of_mem hy]
      exact fun _ => ⟨m, by simpa using r.le⟩
    · have k : x ∈ U.sees tᶜ := by rw [U.sees_compl]; exact xt
      filter_upwards [show ∀ᶠ y in x.f, y ∉ t from k] with y hy
      simp [hy]

/-- Approximation of an envelope by bounded pages through strict margins. -/
lemma Bid.strict [RankCC A] (b : Bid P.surface a D f H) (hH : 0 ≤ H)
    {ε : ℝ} (he : 0 < ε) :
    ∃ p r, Page P H p ∧ 0 < r ∧ Tight D f p r ∧ gap a (P.take p) < ε := by
  let S' := {x | ∃ p r, Page P H p ∧ 0 < r ∧ Tight D f p r ∧ P.take p = x}
  have n : S'.Nonempty :=
    ⟨_, _, _, ⟨P.files_zero.pos, fun _ => ⟨le_rfl,hH⟩⟩, one_pos, by simp [Tight], rfl⟩
  have d : DirectedOn (· ≤ ·) S' := by
    rintro _ ⟨p,r,e,hr,t,rfl⟩ _ ⟨q,s,e',hs,t',rfl⟩
    exact ⟨_, ⟨_, _, e.pair e', lt_min hr hs, (t.mono (min_le_left ..)).pair
      (t'.mono (min_le_right ..)), e.files.take_max e'.files⟩, le_sup_left, le_sup_right⟩
  have h : ∀ x ∈ S', x ≤ a := by
    rintro _ ⟨_,_,e,hr,t,rfl⟩
    exact covers_take b.forms.covers e.files (t.within hr.le)
  obtain ⟨z,u,g⟩ := directed_rank_limit _ n d (fun x hx => rk_mono (h x hx))
    (RankCC.complete ⊥ a) (fun _ hx => ⟨bot_le,h _ hx⟩)
  have az : a ≤ z := bid_le b (fun _ _ e hr t => u ⟨_,_,e,hr,t,rfl⟩)
  obtain ⟨_,⟨p,r,e,hr,t,rfl⟩,l⟩ := g ε he
  exact ⟨p,r,e,hr,t,(gap_mono_left az _).trans_lt l⟩

/-- Lift raw array claims to pricing. -/
lemma PaysPages.pricing [RankCC A] [RankCC B]
    {claim : (Σ i, S i) → ℝ → ℝ → Prop} {low high : U.Sky S → ℝ}
    (w : PaysPages P Q H claim) (hH : 0 ≤ H)
    (c : LocalPrices claim D H low high) :
    Pricing P.surface Q.surface D H low high := by
  intro T E hT hE a₀ a₁ b₀ b₁ f₀ f₁ g₀ g₁ o n l r lo hi
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨p₀,_,P₀,hr,t,hp⟩ := o.strict hH (half_pos he)
  obtain ⟨q₁,_,Q₁,hs,u,hq⟩ := r.strict hH (half_pos he)
  let K := {y | 0 < p₀ y} ∪ {y | 0 < q₁ y}
  have k : P.writes K := P₀.pos.union (by rw [w.same]; exact Q₁.pos)
  have k' : Q.writes K := by rw [← w.same]; exact k
  obtain ⟨p₁,q₀,tp,tq,pu,qu,pk,qk,g⟩ := c.patch (K := K) hH hT hE o.bounded
    n.bounded l.bounded n.soft l.soft lo hi (fun y => (P₀.bound y).1)
    hr hs t u subset_union_left subset_union_right
  have P₁ : Page P H p₁ := ⟨k.subset pk,pu⟩
  have Q₀ : Page Q H q₀ := ⟨k'.subset qk,qu⟩
  have p₁a := covers_take n.forms.covers P₁.files (tp.within le_rfl)
  have q₀b := covers_take l.forms.covers Q₀.files (tq.within le_rfl)
  calc
    _ ≤ gap b₁ (Q.take q₁) + gap (Q.take q₁) b₀ := gap_triangle ..
    _ ≤ ε / 2 + gap (Q.take q₁) (Q.take q₀) := add_le_add hq.le (gap_anti_right q₀b _)
    _ ≤ ε / 2 + gap (P.take p₁) (P.take p₀) := by
      apply add_le_add le_rfl
      apply w.gap_le P₀ P₁ Q₀ Q₁
      exact UFrame.eventually_sites.mpr (U.sees_univ_iff.mp (eq_univ_of_forall g))
    _ ≤ ε / 2 + (gap a₁ a₀ + ε / 2) := add_le_add le_rfl
      ((gap_triangle ..).trans (add_le_add (gap_mono_left p₁a _) hp.le))
    _ = gap a₁ a₀ + ε := by rw [add_left_comm, add_halves]

end OAI.NumberTheory.Langlands.LatticeModifications.Insertion
