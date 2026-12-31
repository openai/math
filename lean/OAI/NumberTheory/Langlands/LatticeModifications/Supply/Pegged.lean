module

public import OAI.NumberTheory.Langlands.Settlement
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Oracle

/-!
# Pegging the plain currency
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

open Filter Finset
open scoped Topology

namespace Vacuum.RateCard
variable (r : RateCard)

/-- Rates ordered on active slots. -/
def Sorted (T : Tray) : Prop :=
  ∀ x ∈ T.badges, ∀ y ∈ T.badges, x.slot = y.slot → T.lags x y → r.rate x ≤ r.rate y

lemma slot_eq {A : Badges} {s x} (a : x ∈ A) (e : x.slot = s)
    (h : ∀ y ∈ A, y.slot = s → r.rate y ≤ r.rate x) :
    r.slot A s = r.rate x := by
  have m : x ∈ A.onSlots {s} := by simp [Badges.onSlots,a,e]
  rw [slot,dite_eq_left ⟨x,m⟩]
  apply le_antisymm _ (le_sup' _ m)
  apply sup'_le
  simpa [Badges.onSlots] using h

lemma slot_pos (A s) : 0 < r.slot A s := by
  rw [slot]; split
  · obtain ⟨_,h⟩ := ‹Finset.Nonempty _›
    exact lt_of_lt_of_le (r.pos _) (le_sup' _ h)
  · exact one_pos

lemma unit_pos (A) : 0 < r.unit A := prod_pos fun _ _ => r.slot_pos ..

lemma unit_mark {A : Badges} {m : Marker} (h : A.slots = m.slots)
    (e : ∀ s ∈ m.slots, r.slot A s = r.rate (m.badge s)) :
    r.unit A = r.scale.unit m := by
  rw [unit,h,Scale.unit,Marker.word,prod_image
    (fun _ _ _ _ e => congrArg Token.slot e)]
  exact prod_congr rfl e

variable {r}
lemma Sorted.sync {T T'} (o : r.Sorted T) (s : T.Sync T') : r.Sorted T' := by
  unfold Sorted
  rw [←s.badges]
  exact fun _ x _ y e h => o _ x _ y e ((s.lags x y).mpr h)

lemma Sorted.top {T} (o : r.Sorted T) {A : Badges} (sub : A ⊆ T.badges)
    {s x} (a : x ∈ A) (e : x.slot = s) (h : ∀ y ∈ A, y.slot = s → y ≠ x → T.lags y x) :
    r.slot A s = r.rate x :=
  r.slot_eq a e fun y b f => by
    rcases eq_or_ne y x with rfl|n; exact le_rfl
    exact o _ (sub b) _ (sub a) (f.trans e.symm) (h _ b f n)

lemma Sorted.marked {T} (o : r.Sorted T) {A : Tokens} {m} (a : T.kit.Marked A m)
    (s : A.pay ⊆ T.badges) (g : A.pay.slots = m.slots) :
    r.unit A.pay = r.scale.unit m :=
  r.unit_mark g fun _ t => o.top s (a.pay t).1 rfl (a.pay t).2

lemma Sorted.testWord {T} (o : r.Sorted T) (n : T.Names) {F R A m}
    (a : TestWord F T.kit R A m) (p : A.Plain) :
    r.unit A.pay = r.scale.unit m :=
  o.marked a.marked (p.badges n a.valid) a.pay_slots

end Vacuum.RateCard

variable {I : Type} {U : UFrame I}

namespace Tray

/-- Speed-separated rates in each slot. -/
def Prices (T : Tray) (U : UFrame I) (r : I → Vacuum.RateCard) : Prop :=
  ∀ x ∈ T.badges, ∀ y ∈ T.badges, x.slot = y.slot → T.lags x y →
    Tendsto (fun i => (r i).rate x / (r i).rate y) U.f (𝓝 0)

lemma Prices.sorted {T} {r : I → Vacuum.RateCard} (p : Prices T U r) :
    ∀ᶠ i in U.f, (r i).Sorted T := by
  unfold Vacuum.RateCard.Sorted
  refine (eventually_all_finset _).mpr fun x hx => (eventually_all_finset _).mpr fun y hy => ?_
  by_cases h : x.slot = y.slot ∧ T.lags x y
  · filter_upwards [(p x hx y hy h.1 h.2).eventually (gt_mem_nhds one_pos)] with i g
    exact fun _ _ => ((div_lt_one (r i |>.pos _)).mp g).le
  · exact Eventually.of_forall fun _ e f => (h ⟨e,f⟩).elim

end Tray

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
