module

public import OAI.NumberTheory.Langlands.Search.Tile.Balance

/-!
# Quote

After passing through some blocks of markers, we estimate the marginal
gain from adding one rectangle.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open scoped BigOperators

variable {g n k : ℕ} {a : Ax g}
variable {L : Type} [CompleteLattice L] [Ranked L]

namespace Tube

variable (p : Tube g n L) (w : World g n L) (J : Meter L)

/-- Value scaled to measure gains as a fraction of tube width. -/
def value (X : L) : ℝ := J.val X / p.width

def credit (z : Zoom g n a) (S : Set (Dot g n a)) : ℝ :=
  p.value J (p.acc w z S)

/-- Marginal value per area. Clamped as used even before verifying
validity of candidates. -/
def ask (X : L) (l : Lab g n a) (r : Shape) : ℝ :=
  min 1 (max 0 ((p.value J (X ⊔ p.piece w l r) - p.value J X) / r.area))

lemma ask_nonneg (X : L) (l : Lab g n a) (r) : 0 ≤ p.ask w J X l r :=
  le_min zero_le_one (le_max_left ..)

lemma ask_le (X : L) (l : Lab g n a) (r) : p.ask w J X l r ≤ 1 :=
  min_le_left ..

lemma value_mono : Monotone (p.value J) :=
  fun _ _ h => div_le_div_of_nonneg_right (J.mono h) p.width_nonneg

lemma value_diff :
    p.value J p.top - p.value J p.bot = J.density p := (sub_div ..).symm

lemma value_super (X Y : L) :
    p.value J X + p.value J Y ≤ p.value J (X ⊓ Y) + p.value J (X ⊔ Y) := by
  rw [value, value, value, value, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (J.supermod ..) p.width_nonneg

namespace OK

variable {p w}
variable [CutOK L]
variable {z : Zoom g n a}
variable (hp : p.OK w a) (hz : z.OK w.c)
include hp hz

lemma credit_add {s : Stamp g n a} (h : s.OK)
    (l : Lab g n a) (S : Set (Dot g n a)) :
    p.credit w J z (S ∪ s.dots l) - p.credit w J z S =
      (z.shape s).area * p.ask w J (p.acc w z S) l (z.shape s) := by
  rw [credit, credit, acc_union, hp.acc_stamp hz h, ← sup_assoc,
    sup_eq_left.mpr (p.bot_le_acc w z)]
  let X := p.acc w z S
  let Y := X ⊔ p.piece w l (z.shape s)
  have le : X ≤ Y := le_sup_left
  have h₀ := sub_nonneg.mpr (p.value_mono J le)
  have h₁ : p.value J Y - p.value J X ≤ (z.shape s).area := by
    rw [value, value, ← sub_div, div_le_iff₀ hp.pos]
    apply (J.lipschitz le).trans
    rw [mul_comm, ← hp.piece_gap hz h l]
    unfold Y
    rw [sup_comm, ← gap_eq]
    exact gap_anti_right (p.bot_le_acc w z) _

  rcases (hz.area_nonneg h).eq_or_lt with h|h
  · rw [← h, zero_mul]
    exact le_antisymm (h₁.trans_eq h.symm) h₀
  rw [ask, max_eq_right (div_nonneg h₀ h.le),
    min_eq_right ((div_le_one h).mpr h₁), mul_div_cancel₀ _ h.ne']


variable {R S V : Set (Dot g n a)}

lemma credit_super (hr : p.Tight w z R) (hs : Down S) (hv : Down V)
    (s : S ⊆ R) (v : V ⊆ R) :
    p.credit w J z S + p.credit w J z V ≤
      p.credit w J z (S ∩ V) + p.credit w J z (S ∪ V) := by
  have rk (U) (hd : Down U) (hu : U ⊆ R) :=
    hp.tight_rank hz (hp.sub_tight hz hr hd hu)
  have hd : Down (S ∩ V) := fun _ _ _ _ h e => ⟨hs h e.1,hv h e.2⟩
  have meet : p.acc w z (S ∩ V) = p.acc w z S ⊓ p.acc w z V := by
    apply eq_of_le_of_rk_ge (le_inf (p.acc_mono w z Set.inter_subset_left)
      (p.acc_mono w z Set.inter_subset_right))
    have e := rk_sup_add_rk_inf (p.acc w z S) (p.acc w z V)
    rw [← acc_union, rk _ (hs.union hv) (Set.union_subset s v), rk _ hs s, rk _ hv v] at e
    rw [rk _ hd (Set.inter_subset_left.trans s)]
    have num := congrArg (fun n : ℕ => (n : ℝ)) (Set.ncard_union_add_ncard_inter S V)
    simp only [Nat.cast_add] at num
    apply le_of_eq
    linear_combination e - p.width * z.unit * num
  rw [credit, credit, credit, credit, meet, acc_union]
  exact p.value_super ..

lemma credit_group {ι : Type} (hr : p.Tight w z R) (hs : Down S) (s : S ⊆ R)
    (f : ι → Set (Dot g n a))
    (hd : ∀ i, Down (f i)) (hf : ∀ i, f i ⊆ R)

    (hi : Pairwise (Function.onFun Disjoint f)) (t : Finset ι) :
    ∑ i ∈ t, (p.credit w J z (S ∪ f i) - p.credit w J z S) ≤
      p.credit w J z (S ∪ ⋃ i ∈ t, f i) - p.credit w J z S := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hit ih =>
    let V := ⋃ j ∈ t, f j
    have dg : Down V := down_iUnion fun _ => down_iUnion fun _ => hd _
    have vg : V ⊆ R := Set.iUnion₂_subset fun _ _ => hf _
    have hj : Disjoint (f i) V :=
      Set.disjoint_iUnion_right.mpr fun _ => Set.disjoint_iUnion_right.mpr fun h =>
        hi (ne_of_mem_of_not_mem h hit).symm
    have h := hp.credit_super J hz hr (hs.union (hd i)) (hs.union dg)
      (Set.union_subset s (hf i)) (Set.union_subset s vg)
    rw [← Set.union_inter_distrib_left, hj.inter_eq, Set.union_empty,
      Set.union_union_union_comm, Set.union_self] at h
    rw [Finset.sum_insert hit, Finset.set_biUnion_insert]
    linear_combination h + ih

end OK
end Tube
end OAI.NumberTheory.Langlands.Search.Tile
