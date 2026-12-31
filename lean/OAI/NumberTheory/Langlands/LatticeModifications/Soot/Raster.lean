module

public import Mathlib.Data.PNat.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Casting
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Dust
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Raster

Two ways of presenting literal `d+1` column choices in every grain:
a hue, or a bit and dot. Unusable combinations of bit and dot get
zero coefficient. We also translate between sign conventions
(plus every multiplier ↔ all the `some` on the other side).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Soot

noncomputable section

open scoped Ac
open Dust

abbrev Dot {α : Type} (d : α → ℕ+) := ∀ j, Fin (d j)
abbrev Hue {α : Type} (d : α → ℕ+) := ∀ j, Option (Fin (d j))

namespace Raster

open CategoryTheory.Langlands

variable {α : Type} {d : α → ℕ+} {G : Finset α}

def clear (b : Bits G) (x : Dot d) : Prop :=
  ∀ j ∈ G, j ∉ b.val → x j = 0

def bit (G : Finset α) (t : Hue d) : Bits G :=
  ⟨G.filter (fun j => (t j).isSome), Finset.mem_powerset.mpr (Finset.filter_subset ..)⟩

def dot (t : Hue d) : Dot d :=
  fun j => (t j).getD 0

def hue [DecidableEq α] (b : Bits G) (x : Dot d) : Hue d :=
  fun j => if j ∈ b.val then some (x j) else none

def low (b : Bits G) : ℕ := G.card - b.val.card

def flip {T : Type*} [Neg T] (b : Bits G) (v : T) : T :=
  if low b % 2 = 0 then v else -v

theorem mem_bit (G : Finset α) (t : Hue d) (j) :
    j ∈ (bit G t).val ↔ j ∈ G ∧ (t j).isSome :=
  Finset.mem_filter

theorem clear_bit (G : Finset α) (t : Hue d) : clear (bit G t) (dot t) := by
  intro j m n
  cases h : t j
  · simp [dot, h]
  · exact (n ((mem_bit ..).mpr ⟨m, by simp [h]⟩)).elim

theorem flip_flip {T : Type*} [AddCommGroup T] (b : Bits G) (v : T) :
    flip b (flip b v) = v := by
  unfold flip
  split
  · rfl
  · exact neg_neg v

theorem bit_congr {s t : Hue d} (e : ∀ j ∈ G, s j = t j) :
    bit G s = bit G t := by
  apply Subtype.ext
  ext j
  rw [mem_bit, mem_bit]
  exact and_congr_right (fun m => by rw [e j m])

section
variable [DecidableEq α]

theorem hue_bit_dot (t : Hue d) {j} (m : j ∈ G) :
    hue (bit G t) (dot t) j = t j := by
  cases h : t j <;> simp [hue, mem_bit, dot, m, h]

theorem bit_hue (b : Bits G) (x : Dot d) : bit G (hue b x) = b := by
  apply Subtype.ext
  ext j
  by_cases m : j ∈ b.val
  · simp [mem_bit, hue, m, b.sub m]
  · simp [mem_bit, hue, m]

theorem clear.dot_hue {b : Bits G} {x : Dot d} (h : clear b x) (j) (m : j ∈ G) :
    dot (hue b x) j = x j := by
  by_cases n : j ∈ b.val
  · simp [dot, hue, n]
  · simp [dot, hue, n, h j m n]

end

variable {T : Type*} [AddCommGroup T]

structure Clean (z : Bits G → Dot d → T) : Prop where
  reads (b) : Reads G (z b)
  zero (b x) : ¬ clear b x → z b x = 0

def frost (z : Bits G → Dot d → T) (t : Hue d) : T :=
  flip (bit G t) (z (bit G t) (dot t))

variable {z : Bits G → Dot d → T}

theorem Clean.reads_frost (h : Clean z) : Reads G (frost z) := by
  intro s t e
  have e' : ∀ j ∈ G, dot s j = dot t j := fun j m => by simp [dot, e j m]
  rw [frost, frost, bit_congr e, h.reads _ e']

variable [DecidableEq α]

open Classical in
def soot (w : Hue d → T) (b : Bits G) (x : Dot d) : T :=
  if clear b x then flip b (w (hue b x)) else 0

theorem Clean.soot_frost (h : Clean z) : soot (frost z) = z := by
  funext b x
  by_cases c : clear b x
  · rw [soot, ite_eq_left c, frost, bit_hue, flip_flip, h.reads _ c.dot_hue]
  · rw [soot, ite_eq_right c, h.zero b x c]

variable {w : Hue d → T}

theorem clean_soot (h : Reads G w) : Clean (G := G) (soot w) where
  reads b x y e := by
    have r : clear b x ↔ clear b y :=
      forall_congr' fun j => forall_congr' fun m => by rw [e j m]
    have t : ∀ j ∈ G, hue b x j = hue b y j := fun j m => by simp [hue, e j m]
    by_cases c : clear b x
    · rw [soot, soot, ite_eq_left c, ite_eq_left (r.mp c), h t]
    · rw [soot, soot, ite_eq_right c, ite_eq_right (mt r.mpr c)]
  zero b x n := ite_eq_right n

theorem frost_soot (h : Reads G w) : frost (G := G) (soot w) = w := by
  funext t
  rw [frost, soot, ite_eq_left (clear_bit G t), flip_flip]
  exact h (fun _ m => hue_bit_dot t m)

theorem flip_hi (p : Pair G) (v : T) : flip p.lo v = -flip p.hi v := by
  have r : p.hi.val.card = p.lo.val.card + 1 := by
    rw [← p.mates.eq, Finset.card_insert_of_notMem p.mates.notMem]
  have := Finset.card_le_card p.hi.sub
  unfold flip low
  split <;> split
  · omega
  · exact (neg_neg v).symm
  · rfl
  · omega

open Function (update)

theorem clear_hi (p : Pair G) (x : Dot d) (e : x p.j = 0) (q) :
    clear p.hi (update x p.j q) ↔ clear p.lo x := by
  unfold clear
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [← p.mates.eq]
  by_cases h : i = p.j
  · subst i; simp [e]
  · simp [h]

theorem hue_hi (p : Pair G) (x : Dot d) (q) :
    hue p.hi (update x p.j q) = update (hue p.lo x) p.j (some q) := by
  funext i
  by_cases h : i = p.j
  · subst i; simp [hue, ← p.mates.eq]
  · simp [hue, ← p.mates.eq, h]

def pair (b : Bits G) (j) (m : j ∈ G) (n : j ∉ b.val) : Pair G where
  j := j
  lo := b
  hi := ⟨insert j b.val, Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨m, b.sub⟩)⟩
  mates := ⟨n, rfl⟩

variable {N : Ac} {X Z : N} {Y : α → N}
variable (φ : ∀ j, Option (Fin (d j)) → Mor X (Y j))

def Row (w : Hue d → Mor Z X) (j : α) (t : Hue d) : Prop :=
  w t ≫ₐ φ j none + ∑ q, w (update t j (some q)) ≫ₐ φ j (some q) = 0

structure Kernel (G : Finset α) (w : Hue d → Mor Z X) : Prop where
  reads : Reads G w
  row (j) : j ∈ G → ∀ t, t j = none → Row φ w j t

def Edge (z : Bits G → Dot d → Mor Z X) (p : Pair G) (x : Dot d) : Prop :=
  z p.lo x ≫ₐ φ p.j none =
    ∑ q, z p.hi (update x p.j q) ≫ₐ φ p.j (some q)

structure Aligned (z : Bits G → Dot d → Mor Z X) : Prop extends Clean z where
  edge (p : Pair G) (x : Dot d) : x p.j = 0 → Edge φ z p x

theorem edge_soot (w : Hue d → Mor Z X) (p : Pair G) (x : Dot d) (e : x p.j = 0) :
    Edge φ (soot w) p x ↔ (clear p.lo x → Row φ w p.j (hue p.lo x)) := by
  unfold Edge
  by_cases c : clear p.lo x
  · have b q : soot w p.hi (update x p.j q) =
        flip p.hi (w (update (hue p.lo x) p.j (some q))) := by
      rw [soot, ite_eq_left ((clear_hi p x e q).mpr c), hue_hi]
    rw [soot, ite_eq_left c, flip_hi p, imp_iff_right c]
    simp only [b]
    by_cases t : low p.hi % 2 = 0
    · simp only [flip, ite_eq_left t, Mor.neg_seq]
      exact neg_eq_iff_add_eq_zero
    · simp only [flip, ite_eq_right t, neg_neg, Mor.neg_seq, Finset.sum_neg_distrib]
      exact eq_neg_iff_add_eq_zero
  · have b q : soot w p.hi (update x p.j q) = 0 :=
      ite_eq_right (mt (clear_hi p x e q).mp c)
    rw [soot, ite_eq_right c]
    simp [b, c]

variable {φ}

theorem Kernel.soot {w : Hue d → Mor Z X} (h : Kernel φ G w) :
    Aligned φ (G := G) (soot w) where
  toClean := clean_soot h.reads
  edge p _ e := (edge_soot _ _ _ _ e).mpr fun _ =>
    h.row p.j p.mates.mem _ (ite_eq_right p.mates.notMem)

theorem Row.congr {w : Hue d → Mor Z X} {s t : Hue d} {j}
    (h : Row φ w j s) (g : Reads G w) (e : ∀ i ∈ G, s i = t i) : Row φ w j t := by
  have b q : w (update s j q) = w (update t j q) := by
    apply g
    intro i m
    by_cases k : i = j
    · subst i; simp
    · simp [k, e i m]
  simpa only [Row, b, g e] using h

theorem Aligned.frost {z : Bits G → Dot d → Mor Z X} (h : Aligned φ z) :
    Kernel φ G (frost z) where
  reads := h.toClean.reads_frost
  row j m t r := by
    have n : j ∉ (bit G t).val := by simp [mem_bit, r]
    let p := pair (bit G t) j m n
    have e : dot t p.j = 0 := clear_bit G t j m n
    have g : Edge φ (soot (Raster.frost z)) p (dot t) := by
      rw [h.toClean.soot_frost]
      exact h.edge p (dot t) e
    have l := (edge_soot _ _ _ _ e).mp g (clear_bit G t)
    exact l.congr h.toClean.reads_frost (fun _ q => hue_bit_dot t q)

theorem res_bit (t : Hue d) {A : Finset α} (s : A ⊆ G) : (bit G t).res A = bit A t := by
  apply Subtype.ext
  ext j
  by_cases m : j ∈ A
  · simp [Bits.res, mem_bit, m, s m]
  · simp [Bits.res, mem_bit, m]

theorem low_union (t : Hue d) {A B : Finset α} (c : CatWords A B G) :
    low (bit G t) = low (bit A t) + low (bit B t) := by
  have h : (bit A t).val ∪ (bit B t).val = (bit G t).val := by
    simp [bit, ← c.eq, Finset.filter_union]
  have r := c.disj.mono (bit A t).sub (bit B t).sub
  have e : G.card = A.card + B.card := by
    rw [← c.eq, Finset.card_union_of_disjoint c.disj]
  have := Finset.card_le_card (bit A t).sub
  have := Finset.card_le_card (bit B t).sub
  unfold low
  rw [e, ← h, Finset.card_union_of_disjoint r]
  omega

variable {X' Z' : N}

theorem flip_tensor [Tensor N] {A B : Finset α} (c : CatWords A B G)
    (t : Hue d) (f : Mor Z X) (g : Mor Z' X') :
    flip (bit A t) f ⊗ₐ flip (bit B t) g = flip (bit G t) (f ⊗ₐ g) := by
  have := low_union t c
  unfold flip
  split <;> split <;> split <;> first | omega | rfl | simp only [neg_tMap, tMap_neg, neg_neg]

omit [DecidableEq α] in
theorem flip_seq (b : Bits G) (f : Mor Z X) (g : Mor X X') :
    flip b f ≫ₐ g = flip b (f ≫ₐ g) := by
  unfold flip
  split
  · rfl
  · exact Mor.neg_seq ..

omit [DecidableEq α] in
theorem seq_flip (b : Bits G) (f : Mor Z X) (g : Mor X X') :
    f ≫ₐ flip b g = flip b (f ≫ₐ g) := by
  unfold flip
  split
  · rfl
  · exact Mor.seq_neg ..

omit [DecidableEq α] in
theorem frost_top (z : Bits G → Dot d → T) (x : Dot d) :
    frost z (fun j => some (x j)) = z (Bits.top G) x := by
  have b : bit G (fun j => some (x j)) = Bits.top G := by
    apply Subtype.ext
    ext
    simp [mem_bit, Bits.top]
  rw [frost, b, flip, ite_eq_left (show low (Bits.top G) % 2 = 0 by simp [low, Bits.top])]
  rfl

end Raster

end

end OAI.NumberTheory.Langlands.LatticeModifications.Soot
