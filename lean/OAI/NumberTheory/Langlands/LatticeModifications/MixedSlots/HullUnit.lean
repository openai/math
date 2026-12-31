module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Hull
import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.CouponFilm

/-!
# The empty product for box hulls
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open Capsule Filter

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {X : I → Type}
  [∀ i, LocalCore (C i)]
  {v : Viewport U}

open Classical

def pick (X : I → Type) (i : I) : Finset (X i) :=
  if _ : Nonempty (X i) then {ofNonempty} else ∅

/-- At the empty product: unit rank cut, unrelated to the pose. -/
lemma hull_pick {x : Capsule C X} (hx : x.Valid U)
    (unit : ∀ i, x.unit i = 1)
    (const : ∀ i y z, x.cut i y = x.cut i z)
    (le : ∀ i y, rk (x.cut i y) ≤ 1) :
    Hull x hx v Set.univ 0 1 (fun _ => {pick X}) := by
  have ok : x.ListOK U Set.univ (pick X) := by
    refine ⟨hx.mass_le.imp (fun _ b => b.mono fun i hi => le_trans ?_ hi),
      Eventually.of_forall (fun _ _ _ => trivial)⟩
    unfold pick
    split <;> simp [(x.mass_pos i).le]
  intro h
  rcases le_or_gt h 0 with hh|hh
  · refine ⟨⊥, Surface.forms_free _ (fun _ _ => hh), ?_, fun ht => (ht.not_ge hh).elim⟩
    rw [cap, ite_eq_left hh]
    exact tailLE_of_le le_rfl
  obtain ⟨a, q⟩ := ok.quote hx v h
  refine ⟨a, ?_, ?_, fun _ => ?_⟩
  · have tight : x.Snug v Set.univ h (x.trays v (pick X) h) := by
      intro ε he
      refine Eventually.of_forall fun i ξ _ => ?_
      have ne : Nonempty (X i) := ⟨ξ⟩
      rw [trays, pick, dite_eq_left ne, Finset.sup_singleton]
      unfold Capsule.item
      rw [const i ξ ofNonempty, gap_self]
      exact mul_nonneg he.le (mul_nonneg (v.width_pos i).le (x.mass_pos i).le)
    exact (tight.paid hx q.shows).sold fun _ he => ⟨_, _, q, by simpa using he⟩
  · have rate i (hw : v.width i * h ≤ v.W i) :
        rate (x.trays v (pick X) h i) ≤ 1 := by
      rw [trays, pick]
      split
      · rw [Finset.sup_singleton]
        exact (tail_rate hw _).trans (le _ _)
      · rw [Finset.sup_empty, rate_bot]; exact zero_le_one
    rw [cap, ite_eq_right hh.not_ge]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    intro s hs
    simp only [clip, gap, inf_bot_eq, sub_sub_sub_cancel_right]
    refine le_of_tendsto (q.shows.tendsto.sub (q.shows.lower s).tendsto) ?_
    filter_upwards [v.wide h] with i hi
    rw [← sub_div, div_le_iff₀ (Sound.scale_pos ..), ← h_cost]
    refine (((len (C i)).profile_zero_le_iff _ _).mp (rate i hi) _).trans_eq ?_
    change max (v.width i * s) 0 * 1 = _ * (v.width i * x.unit i)
    rw [unit, max_eq_left (mul_pos (v.width_pos _) hs).le]
    ring
  · constructor
    · rintro _ rfl; exact ok
    · exact fun _ he => ⟨_, rfl, _, q, by simpa using he⟩

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
