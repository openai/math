module

public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Pricing
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Tip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Auction: adding the local increases

Paper 4, `force:insert`, and variations for contact and jets. An auction
gives a family of bidding regions. We seek a lower bound on the gain
from raising bids simultaneously. We give the summation argument for all
auctions, then show how to lower bound a summand via a priced reservation
with a `Tip` of offers. Typically get length of altered reservation from
energy (`Tip.gain`). Use e.g. by applying `Law.le_clip`, `Law.tip_le`
in turn.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Insertion

/-- Auction on sites `X` with bidders `I`. Income measured on changing
offers at each region from `top - step` to `top`. -/
structure Auction (X I : Type*) where
  region : I → Set X
  top : X → ℝ
  step : ℝ

namespace Auction
variable {X I A B : Type*}

def hall (w : Auction X I) : Set X := ⋃ i, w.region i

def others (w : Auction X I) (i : I) : Set X := ⋃ j ≠ i, w.region j

lemma subset_hall (w : Auction X I) (i : I) : w.region i ⊆ w.hall :=
  Set.subset_iUnion ..

lemma others_subset (w : Auction X I) (i : I) : w.others i ⊆ w.hall :=
  Set.iUnion₂_subset fun j _ => w.subset_hall j

lemma union_others (w : Auction X I) (i : I) :
    w.region i ∪ w.others i = w.hall := by
  refine Set.Subset.antisymm (Set.union_subset (w.subset_hall i) (w.others_subset i)) ?_
  refine Set.iUnion_subset fun j => ?_
  by_cases e : j = i
  · subst j; exact Set.subset_union_left
  · exact fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨j,e,hx⟩)

variable [Lattice A] [Ranked A] [Lowers A] [OrderBot A]

/-- Marginal gain when bidding last. Only use when both envelopes exist
(e.g., with `Law`). -/
def gain (w : Auction X I) (P : Surface X A) (i : I) : ℝ :=
  gap (P.env w.hall w.top)
    (lower w.step (P.env w.hall w.top) ⊔ P.env (w.others i) w.top)

variable [TopologicalSpace X]

/-- We need the top offers on each open region to have envelopes. -/
structure Law (w : Auction X I) (P : Surface X A) : Prop where
  isOpen : ∀ i, IsOpen (w.region i)
  soft : Soft w.hall w.top
  forms : ∀ ⦃s⦄, s ⊆ w.hall → IsOpen s → P.Forms (P.env s w.top) s w.top

variable {P : Surface X A} {w : Auction X I}

lemma law (rich : P.Rich w.hall) (o : ∀ i, IsOpen (w.region i))
    (s : Soft w.hall w.top) :
    w.Law P :=
  ⟨o, s, fun _ h u => rich h (s.restrict u h)⟩

namespace Law

lemma isOpen_others (v : w.Law P) (i : I) : IsOpen (w.others i) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => v.isOpen _

lemma forms_hall (v : w.Law P) : P.Forms (P.env w.hall w.top) w.hall w.top :=
  v.forms (Set.Subset.refl _) (isOpen_iUnion v.isOpen)

lemma forms_others (v : w.Law P) (i : I) :
    P.Forms (P.env (w.others i) w.top) (w.others i) w.top :=
  v.forms (w.others_subset i) (v.isOpen_others i)

lemma forms_region (v : w.Law P) (i : I) :
    P.Forms (P.env (w.region i) w.top) (w.region i) w.top :=
  v.forms (w.subset_hall i) (v.isOpen i)

lemma gain_eq (v : w.Law P) (i : I) :
    w.gain P i = gap (P.env (w.region i) w.top)
      (lower w.step (P.env w.hall w.top) ⊔ P.env (w.others i) w.top) := by
  have e := ((v.forms_region i).union (v.forms_others i)).env
  rw [union_others] at e
  rw [gain, e, gap_eq, gap_eq, sup_assoc, sup_eq_right.mpr le_sup_right]

lemma sum_gain_le (v : w.Law P) (s : Finset I) :
    ∑ i ∈ s, w.gain P i ≤
      gap (P.env (⋃ i ∈ s, w.region i) w.top) (lower w.step (P.env w.hall w.top)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.sum_empty).trans_le (gap_nonneg ..)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, v.gain_eq i, Finset.set_biUnion_insert]
    have sub : ⋃ j ∈ s, w.region j ⊆ w.others i :=
      Set.iUnion₂_subset fun j hj _ h =>
        Set.mem_iUnion₂.mpr ⟨j, ne_of_mem_of_not_mem hj hi, h⟩
    have p := v.forms (sub.trans (w.others_subset i))
      (isOpen_iUnion fun _ => isOpen_iUnion fun _ => v.isOpen _)
    have q := p.extend (v.forms_others i) sub
    refine le_trans (add_le_add (gap_anti_right (sup_le_sup le_rfl q) _) ih) ?_
    rw [((v.forms_region i).union p).env, gap_eq, gap_eq, gap_eq, sup_assoc,
      sup_comm (lower _ _), sub_add_sub_cancel]

/-- Sum the marginal estimates to get income. No disjointness needed for
this direction. -/
lemma le_clip [Fintype I] (v : w.Law P) (b : I → ℝ)
    (h : ∀ i, b i ≤ w.gain P i) :
    ∑ i, b i ≤ clip (P.env w.hall w.top) ⊥ w.step := by
  rw [clip_eq_gap, sup_bot_eq]
  apply le_trans (Finset.sum_le_sum fun i _ => h i)
  simpa only [Finset.mem_univ, Set.iUnion_true, hall] using v.sum_gain_le Finset.univ

variable [Lattice B] [Ranked B] [Lowers B]

/-- Marginal estimate by two bids on the reserve. The inputs
`bd,` `price,` `cheap,` `dear` all through one price ceiling `H`.
Only this issuer's region needs an upper price; all changes in
the reservation should be confined to this region and outside
the competition. -/
lemma tip_le {Q : Surface X B} {low high : X → ℝ}
    {H δ κ : ℝ} {a b : B} {E : Set X} {T : X → Tip ℝ}
    (v : w.Law P) (i : I)
    (δ0 : 0 ≤ δ) (κ0 : 0 ≤ κ)
    (rise : raise δ κ ≤ w.step)
    (sub : w.hall ⊆ E)
    (good : ∀ x ∈ E, (T x).Good κ)
    (spot : ∀ x ∈ E, ¬ (T x).Flat → x ∈ w.region i ∧ x ∉ w.others i)
    (bd : ∀ x ∈ w.hall, w.top x ≤ H)
    (price : Pricing P Q w.hall H low high)
    (cheap : Bid Q a E (fun x => (T x).lower δ) H)
    (dear : Bid Q b E (fun x => (T x).upper δ) H)
    (lo : ∀ x ∈ w.hall, w.top x - (T x).apex ≤ low x)
    (hi : ∀ x ∈ w.region i, high x ≤ w.top x - (T x).apex + δ^2 * κ) :
    gap b a ≤ w.gain P i := by
  classical
  have pos : 0 ≤ w.step := le_trans (by unfold raise; positivity) rise
  have whole : Bid P _ w.hall w.top H := ⟨v.soft, v.forms_hall, bd⟩
  have rest : Bid P _ (w.others i) w.top H :=
    ⟨v.soft.restrict (v.isOpen_others i) (w.others_subset i), v.forms_others i,
      fun _ hx => bd _ (w.others_subset i hx)⟩
  refine price (Set.Subset.refl _) sub ((whole.sub_const pos).annex rest (w.others_subset i))
    whole cheap dear ?_ ?_
  · intro x hx _
    refine le_trans ?_ (le_max_right ..)
    split
    · rename_i h
      have fl : (T x).Flat := by_contra fun hn => (spot _ (sub hx) hn).2 h
      rw [max_eq_right (sub_le_self _ pos), (fl.value _).1]
      linarith only [lo x hx]
    · linarith only [lo x hx, ((good x (sub hx)).discount δ0).trans rise]
  · intro x hx he
    have hne := (le_max_right ..).trans_lt he
    have not_flat : ¬ (T x).Flat := fun fl =>
      hne.ne ((fl.value δ).1.trans (fl.value δ).2.symm)
    have here := (spot _ hx not_flat).1
    refine ⟨w.subset_hall i here, ?_⟩
    linarith only [hi x here, (good x hx).secure δ0 hne]

end Law
end Auction
end OAI.NumberTheory.Langlands.LatticeModifications.Insertion
