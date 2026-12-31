module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Oracle

/-!
# One arbitrary test range
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


structure Job where
  R : ℝ
  e : ℝ
  d : ℝ
  t : Tune
  pos : 0 < R
  epos : 0 < e
  dpos : 0 < d

namespace Job
variable (j : Job)

def R' := j.R + j.R
def L := j.R' + 1
def η := j.t.tol j.L j.e j.d
def count := j.t.count j.L j.e j.d

lemma small : j.R ≤ j.R' := le_add_of_nonneg_right j.pos.le
lemma Lpos : 0 < j.L := add_pos (j.pos.trans_le j.small) one_pos
lemma ηpos : 0 < j.η := (j.t.pos _ _ _ j.Lpos j.epos j.dpos).2.1

end Job

/-- Local joint certificates on one shelf. -/
structure Swivel {N : Ac.{0}} [Tensor N] (S : Shelf) (r : RateCard)
    (c : Cost N) (b : Book N Badge) (j : Job) : Prop where
  trim (X Y) : S.Multi X → S.Multi Y → Disjoint X Y → S.Lags Y X →
    UpTo j.L (X ∪ Y) → Fat j.d Y →
    Insert.Single c (b.mul X Y (X ∪ Y)) (some (j.η * r.unit Y)) (j.e * r.unit X)
  bank {n} : j.count ≤ n → ∀ A (Y Z : Fin n → Badges), S.Bank A Y Z → UpTo j.L A →
    ∀ t, ((t = none ∧ ∀ i, Balanced (Z i)) ∨
      (t = some (j.η * r.unit A) ∧ ∀ i, Fat j.d (Z i))) →

    Insert.Row c (fun i => b.mul (Y i) (Z i) A)
      (fun i => r.copies A (Y i) n) t (j.e * r.unit A)

variable {S : Shelf}

lemma bank_size {A} {n} {Y Z : Fin n → Badges}
    (h : S.Bank A Y Z) : n ≤ S.inventory.card := by
  obtain ⟨c,m⟩ := h.total.nonempty
  obtain ⟨x,g⟩ := Classical.axiomOfChoice
    (h.privateMax c.1 (mem_image_of_mem _ m))
  have v : univ.image x ⊆ S.inventory :=
    image_subset_iff.mpr fun i _ => (h.left i).sub (g i).1.1
  have xi : Function.Injective x :=
    fun i j e => by_contra fun d => (g i).2 j d (e.symm ▸ (g j).1.1)
  simpa [card_image_of_injective _ xi] using card_le_card v

variable {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
    {r : I → RateCard} {c : ∀ i, Cost (N i)} {b : ∀ i, Book (N i) Badge}

lemma swivel (j : Job) (h : Joint U S j.t r c b) :
    ∀ᶠ i in U.f, Swivel S (r i) (c i) (b i) j := by
  let Words := ↥(S.inventory.powerset)
  have g : ∀ᶠ i in U.f, ∀ X Y : Words, S.Multi X → S.Multi Y → Disjoint X.val Y.val →
      S.Lags Y X → UpTo j.L (X.val ∪ Y.val) → Fat j.d Y →
      Insert.Single (c i) ((b i).mul X Y (X.val ∪ Y.val))
        (some (j.η * (r i).unit Y)) (j.e * (r i).unit X) := by

    simp only [eventually_all]
    exact fun X Y => h.trim j.Lpos j.epos j.dpos X Y
  have k : ∀ᶠ i in U.f, ∀ n ∈ range (S.inventory.card+1), j.count ≤ n →
      ∀ (A : Words) (Y Z : Fin n → Words),
        S.Bank A (fun l => Y l) (fun l => Z l) → UpTo j.L A →
        ∀ t, ((t = none ∧ ∀ l, Balanced (Z l)) ∨
          (t = some (j.η * (r i).unit A) ∧ ∀ l, Fat j.d (Z l))) →
        Insert.Row (c i) (fun l => (b i).mul (Y l) (Z l) A)
          (fun l => (r i).copies A (Y l) n) t (j.e * (r i).unit A) := by
    refine (eventually_all_finset _).mpr fun n _ => ?_
    simp only [eventually_all]
    exact fun m A Y Z =>
      h.bank j.Lpos j.epos j.dpos n m A (fun l => Y l) (fun l => Z l)
  filter_upwards [g,k] with i g k
  constructor
  · intro X Y x y
    exact g ⟨X,mem_powerset.mpr x.sub⟩ ⟨Y,mem_powerset.mpr y.sub⟩ x y
  · intro n m A Y Z z
    exact k n (mem_range.mpr (Nat.lt_succ_of_le (bank_size z))) m
      ⟨A,mem_powerset.mpr z.total.sub⟩
      (fun l => ⟨Y l,mem_powerset.mpr (z.left l).sub⟩)
      (fun l => ⟨Z l,mem_powerset.mpr (z.right l).sub⟩) z


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
