module

public import OAI.NumberTheory.RankCircuits.ScoreSector.Mono

/-! ## Finite character of sector price and infinite contractions -/

@[expose] public section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

lemma Local.exists_inner_inverse {f : Y → X} (hf : M.Local L f) [Nonempty Y] :
    ∃ g, L.Local M g ∧ ∀ y, f (g (f y)) = f y := by
  let inv (s : S) := Function.invFun (fun y => L.coord s (f y))
  choose g hg using fun x : X => M.glue (Classical.arbitrary Y) (fun s => inv s (L.coord s x))
  refine ⟨g, fun s x y h => M.trans (hg x s) ?_, fun y => L.separate (fun s => ?_)⟩
  · rw [L.at_coord s _ _ h]
    exact M.symm (hg y s)
  · refine L.trans (hf _ (hg _ s)) ((L.coord_eq_iff ..).mp ?_)
    exact Function.invFun_eq (f := fun y => L.coord s (f y)) ⟨y,rfl⟩

/-- A set is finite if locally each element comes from a finite set of representatives. -/
lemma finite_of_local_cover (hL : L.supp.Finite) {t : Set X}
    [Finite Y] (f : Y → X) (h : ∀ x ∈ t, ∀ s, ∃ y, L.rel s x (f y)) :
    t.Finite := by
  have : Finite ↥L.supp := hL
  choose g hg using fun x : t => fun s : L.supp => h x x.property s
  change Finite ↥t
  refine Finite.of_injective g fun x y e => Subtype.ext (L.separate fun s => ?_)
  by_cases hs : s ∈ L.supp
  · refine L.trans (hg x ⟨s,hs⟩) ?_
    rw [e]
    exact L.symm (hg y ⟨s,hs⟩)
  · exact L.rel_of_notMem hs _ _

lemma exists_rectangle (hL : L.supp.Finite) {u : Set X} (hu : u.Finite) :
    ∃ t : Set X, u ⊆ t ∧ L.Rectangle t ∧ t.Finite := by
  have : Finite ↥u := hu
  refine ⟨{x | ∀ s, ∃ y : u, L.rel s x y}, fun x hx s => ⟨⟨x,hx⟩, L.refl _ _⟩,
    fun _ x h s => ?_, finite_of_local_cover hL (Y := u) Subtype.val (fun _ h => h)⟩
  obtain ⟨z, hz, hxz⟩ := h s
  obtain ⟨y, hy⟩ := hz s
  exact ⟨y, L.trans hxz hy⟩

end OAI.NumberTheory.Transcendence.Tensor.Layout

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial
variable [Field K] {v : AbsoluteValue K ℝ} (P : Price W v) {U : Y → K} {u : Y → ℝ}
  {z : EReal}

lemma sector_le_of_finite_match
    (h : ∀ s : Set X, s.Finite → s.Nonempty →
      ∃ (w' : X → ℝ) (T' : X → K),
        s.EqOn w w' ∧ s.EqOn T T' ∧ P.sector L w' T' ≤ z) :
    P.sector L w T ≤ z := by
  refine P.sector_le fun t ht a ha => ?_
  let f (p : t.A × t.I) := t.word p.1 p.2
  have : Nonempty t.A := ⟨a⟩
  obtain ⟨w', T', hw, hT, hp⟩ := h _ (Set.finite_range f) (Set.range_nonempty f)
  have hs (b) : t.score w b = t.score w' b :=
    Finset.sum_congr rfl fun i _ => hw ⟨(b,i),rfl⟩
  have hr : t.read T = t.read T' :=
    funext fun b => Finset.prod_congr rfl fun i _ => hT ⟨(b,i),rfl⟩
  have ht' : t.Flat w' := fun _ _ => by rw [← hs, ← hs, ht]
  rw [payoff, hs, hr]
  exact (P.payoff_le_sector ht' (hr ▸ ha)).trans hp

lemma sector_le_of_cofinal
    (h : ∀ s : Set X, s.Finite → s.Nonempty →
      ∃ (Y : Type) (M : Layout S Y) (f : Y → X),
        M.Local L f ∧ s ⊆ Set.range f ∧ P.sector M (fun y => w (f y)) (fun y => T (f y)) ≤ z) :
    P.sector L w T ≤ z := by
  refine P.sector_le_of_finite_match fun s hs hne => ?_
  obtain ⟨Y, M, f, hf, hsf, hp⟩ := h s hs hne
  obtain ⟨_,y,_⟩ := hne.mono hsf
  have : Nonempty Y := ⟨y⟩
  obtain ⟨g,hg,he⟩ := hf.exists_inner_inverse
  have hx {x} (h : x ∈ s) : x = f (g x) := by obtain ⟨a,rfl⟩ := hsf h; exact (he a).symm
  exact ⟨_, _, fun _ h => congrArg w (hx h), fun _ h => congrArg T (hx h),
    (P.sector_pull_le (fun y => w (f y)) (fun y => T (f y)) hg).trans hp⟩

lemma sector_le_of_rectangle (hL : L.supp.Finite)
    (h : ∀ (s : Set X) (hs : L.Rectangle s), s.Finite →
      P.sector hs.layout (fun x => w x) (fun x => T x) ≤ z) :
    P.sector L w T ≤ z := by
  refine P.sector_le_of_cofinal fun u hu _ => ?_
  obtain ⟨s, hus, hs, hfin⟩ := Layout.exists_rectangle hL hu
  exact ⟨_, _, _, hs.local_val, fun x hx => ⟨⟨x,hus hx⟩,rfl⟩, h s hs hfin⟩

lemma sector_le_of_contract_finsum (L : Layout S X) (hM : M.supp.Finite) (w : X → ℝ)
    {D : X × Y → K}
    (hfin : ∀ x, (Function.support fun y => D (x,y)).Finite)
    (he : ∀ x, T x = ∑ᶠ y, D (x,y)) :
    P.sector L w T ≤ P.sector (L.prod M) (fun z => w z.1) D := by
  refine P.sector_le_of_finite_match fun s hs _ => ?_
  obtain ⟨t, hst, ht, htfin⟩ := Layout.exists_rectangle hM (hs.biUnion fun x _ => hfin x)
  let := htfin.fintype
  refine ⟨w, fun x => ∑ y : t, D (x,y), fun _ _ => rfl, fun x hx => ?_, ?_⟩
  · rw [he, finsum_eq_sum_of_support_subset_of_finite _ _ htfin]
    · exact Finset.sum_subtype _ (fun _ => htfin.mem_toFinset) _
    · exact fun _ hy => hst (Set.mem_biUnion hx hy)
  · refine (P.sector_le_of_contract L ht.layout w (D := fun p => D (p.1,p.2)) (fun _ => rfl)).trans ?_
    have hh := P.sector_pull_le (fun p : X × Y => w p.1) D ((L.local_fst _).prod (ht.local_val.comp (L.local_snd _)))
    exact hh

lemma sector_le_of_pull_contract_finsum {Z : Type}
    {N : Layout S Z} (hN : N.supp.Finite) (f : Y × Z → X) (g : Y × Z → K)
    (hw : L.IsScore w) (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g)
    (hfin : ∀ y, (Function.support fun z => T (f (y,z)) * g (y,z)).Finite)
    (he : ∀ y, U y = ∑ᶠ z, T (f (y,z)) * g (y,z))
    (hi : ∀ i, T (f i) ≠ 0 → g i ≠ 0 → u i.1 + Real.log (v (g i)) ≤ w (f i)) :
    P.sector M u U ≤ P.sector L w T :=
  (P.sector_le_of_contract_finsum M hN u (D := fun i => T (f i) * g i) hfin he).trans
    (P.sector_le_of_pull_mul hw hf hg (fun _ => rfl) (fun i h =>
      hi i (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
