module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.BooleanAlgebra
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order

/-!
# Interleaving digit scans

In the bulk construction (leaf and internal node), we combine many rows,
with disjoint sets of leading digits. Counting conditional price gains
naively digit-by-digit is problematic: a higher layer of one row could
already be paying for a low digit via a cross term with lower layers of the
same row. Instead we delete each layer across **all** digits after charging
its leading digit.

The abstract `Scan` below packages this deletion argument so each row is
considered in isolation. Pricing an active digit of a row must work **in
presence of arbitrary independent spectators whose outputs vanish through
that digit**. This criterion is satisfied using MT decoupling and
homogeneity of the fragment calculation (see application). The abstraction
works in a commutative monoid of “context + output modulo precision n”
frames, with a price and a predicate for “supported on resource keys `S`,
output transparent through h digits”.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

/-- An abstract digit scanner model. -/
structure Game (F : Type*) [AddCommMonoid F] where
  n : ℕ
  price : F → ℝ
  valid : Set ℕ → ℕ → F → Prop
  valid_mono : ∀ {S h x T k}, valid S h x → S ⊆ T → k ≤ h → valid T k x
  valid_add : ∀ {S h x y}, valid S h x → valid S h y → valid S h (x+y)
  valid_zero : ∀ S h, valid S h 0
  price_zero : 0 ≤ price 0
  price_add : ∀ {S T x y}, Disjoint S T → valid S n x → valid T n y →
    price x + price y ≤ price (x+y)

namespace Game

variable {F : Type*} [AddCommMonoid F] (G : Game F)

open Classical in
/-- A scan from frame `x` at digit `h` attaining final price at least `p`,
active only at digits in `D`. At one digit, we delete to a new frame
and a new price target. -/
inductive Scan (S D : Set ℕ) : ℕ → F → ℝ → Prop
  | done {x p} : G.valid S G.n x → p ≤ G.price x → Scan S D G.n x p
  | step {h x p x' p'} : h < G.n →
      G.valid S h x → (h ∉ D → G.valid S (h+1) x) →
      (∀ z, G.valid Sᶜ (if h ∈ D then h+1 else 0) z →
        p - p' + G.price (x' + z) ≤ G.price (x + z)) →
      Scan S D (h+1) x' p' → Scan S D h x p

namespace Scan

variable {G} {S T D E : Set ℕ} {h : ℕ} {x y : F} {p q : ℝ}

lemma valid (s : G.Scan S D h x p) : G.valid S h x := by
  cases s <;> assumption

lemma le (s : G.Scan S D h x p) : h ≤ G.n := by
  cases s <;> omega

lemma price (s : G.Scan S D h x p) : p ≤ G.price x := by
  induction s with
  | done _ h => exact h
  | step _ _ _ hz _ ih =>
    specialize hz 0 (G.valid_zero ..)
    rw [add_zero, add_zero] at hz
    exact le_trans (by rw [sub_add]; simpa only [le_sub_self_iff] using sub_nonpos.mpr ih) hz

lemma widen (s : G.Scan S D h x p) (hS : S ⊆ T) : G.Scan T D h x p := by
  induction s with
  | done hv hp => exact done (G.valid_mono hv hS le_rfl) hp
  | step h hv hf hz _ ih =>
    exact step h (G.valid_mono hv hS le_rfl) (fun n => G.valid_mono (hf n) hS le_rfl)
      (fun z v => hz z (G.valid_mono v (Set.compl_subset_compl.mpr hS) le_rfl)) ih

lemma start (s : G.Scan S D h x p) {k} (hk : k ≤ h) : G.Scan S D k x p := by
  induction hk using Nat.decreasingInduction with
  | self => exact s
  | of_succ i hi ih =>
    exact step (Nat.lt_of_succ_le ih.le)
      (G.valid_mono ih.valid (le_refl S) (Nat.le_succ _))
      (fun _ => ih.valid) (fun _ _ => by rw [sub_self, zero_add]) ih

lemma zero (G : Game F) (S D) (hle : h ≤ G.n) : G.Scan S D h 0 0 :=
  (done (G.valid_zero ..) G.price_zero).start hle

open Classical in
theorem add (hd : Disjoint D E) (hs : Disjoint S T)
    (sx : G.Scan S D h x p) (sy : G.Scan T E h y q) :
    G.Scan (S ∪ T) (D ∪ E) h (x + y) (p + q) := by
  have ha {x y k} (hx : G.valid S k x) (hy : G.valid T k y) :
      G.valid (S ∪ T) k (x + y) :=
    G.valid_add (G.valid_mono hx Set.subset_union_left le_rfl)
      (G.valid_mono hy Set.subset_union_right le_rfl)
  induction sx generalizing y q with
  | done v e =>
    exact done (ha v sy.valid)
      ((add_le_add e sy.price).trans (G.price_add hs v sy.valid))
  | @step h x p x' p' hh xv xf xz sx ih =>
    cases sy with
    | done => omega
    | @step _ _ _ y' q' _ yv yf yz sy =>
      refine step hh (ha xv yv) (fun hn =>
        ha (xf (hn ∘ Or.inl)) (yf (hn ∘ Or.inr))) ?_ (ih sy)
      intro z vz
      have hz {U} (hu : U ⊆ S ∪ T) {A} (ha : A ⊆ D ∪ E) :
          G.valid Uᶜ (if h ∈ A then h+1 else 0) z := by
        refine G.valid_mono vz (Set.compl_subset_compl.mpr hu) ?_
        split
        · next hn => exact (ite_eq_left (ha hn)).symm.le
        · exact Nat.zero_le _
      specialize xz (y + z) (G.valid_add (by
          split
          · next hD => exact G.valid_mono (yf (Set.disjoint_left.mp hd hD)) hs.le_compl_left le_rfl
          · exact G.valid_mono yv hs.le_compl_left (Nat.zero_le _))
        (hz Set.subset_union_left Set.subset_union_left))
      specialize yz (x' + z) (G.valid_add
        (G.valid_mono sx.valid hs.le_compl_right (by split <;> omega))
        (hz Set.subset_union_right Set.subset_union_right))
      rw [add_sub_add_comm, add_assoc, add_comm x' y', add_assoc y', add_assoc x]
      exact (add_le_add le_rfl yz).trans (by rw [add_left_comm y]; exact xz)

lemma change (sx : G.Scan S D h x p) (vy : G.valid S h y)
    (fy : h < G.n → h ∉ D → G.valid S (h+1) y)
    (hxy : ∀ z, G.valid Sᶜ 0 z → q - p + G.price (x + z) ≤ G.price (y + z)) :
    G.Scan S D h y q := by
  cases sx with
  | done _ e =>
    apply done vy
    specialize hxy 0 (G.valid_zero ..)
    rw [add_zero, add_zero] at hxy
    refine le_trans ?_ hxy
    rw [sub_add, le_sub_self_iff, sub_nonpos]
    exact e
  | @step _ _ _ _ p' hn _ _ xz sx =>
    refine step hn vy (fy hn) (fun z vz => ?_) sx
    rw [← sub_add_sub_cancel q p p', add_assoc]
    exact (add_le_add le_rfl (xz z vz)).trans
      (hxy z (G.valid_mono vz (le_refl _) (Nat.zero_le _)))

lemma next_valid (sx : G.Scan S D h x p) (hn : h < G.n) (hd : h ∉ D) :
    G.valid S (h+1) x := by
  cases sx with
  | done => omega
  | step _ _ f => exact f hd

lemma weaken (sx : G.Scan S D h x p) (hle : q ≤ p) :
    G.Scan S D h x q :=
  sx.change sx.valid sx.next_valid (fun _ _ => add_le_of_nonpos_left (sub_nonpos.mpr hle))

lemma active (hn : h < G.n) (hd : h ∈ D) (vx : G.valid S h x)
    (sy : G.Scan S D (h+1) y q)
    (hxy : ∀ z, G.valid Sᶜ (h+1) z → p - q + G.price (y + z) ≤ G.price (x + z)) :
    G.Scan S D h x p :=
  step hn vx (fun hh => (hh hd).elim) (by simpa only [ite_eq_left hd]) sy

lemma sum {ι : Type*} {I : Finset ι} {S D : ι → Set ℕ}
    {x : ι → F} {p : ι → ℝ} (hle : h ≤ G.n)
    (hs : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hx : ∀ i ∈ I, G.Scan (S i) (D i) h (x i) (p i)) :
    G.Scan (⋃ i ∈ I, S i) (⋃ i ∈ I, D i) h (∑ i ∈ I, x i) (∑ i ∈ I, p i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    apply zero G _ _ hle
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have step (t : ι → Set ℕ) : (⋃ j ∈ insert i I, t j) = t i ∪ ⋃ j ∈ I, t j := by
      change (⋃ j ∈ ((insert i I : Finset ι) : Set ι), t j) = _
      rw [Finset.coe_insert,Set.biUnion_insert]; rfl
    rw [step,step]
    rw [Finset.forall_mem_insert] at hx
    apply add _ _ hx.1 (ih hx.2)
    · simp only [Set.disjoint_iUnion_right]
      exact fun j hj => hd (fun e => hi (e ▸ hj))
    · simp only [Set.disjoint_iUnion_right]
      exact fun j hj => hs (fun e => hi (e ▸ hj))

end Scan
end Game
end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
