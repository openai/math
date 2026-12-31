module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Group.Int.Defs

/-!
# Flags of finite sets

P3 §22 (col:support). Use augmented cochains on barycentric subdivision,
flags oriented from their largest simplex down.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper.Flags

open List

abbrev Face := Finset ℕ
abbrev Path := List Face

def carrier : Path → Face
  | [] => ∅
  | x :: _ => x

/-- Length (so the simplicial degree is one less). -/
def len (s : Path) : ℤ := s.length

lemma len_nil : len [] = 0 := rfl
lemma len_cons (x s) : len (x :: s) = len s + 1 := by simp [len]
lemma len_nonneg (s) : 0 ≤ len s := Int.natCast_nonneg _

/-- A flag (including empty). -/
structure Cell (J : Set ℕ) (s : Path) : Prop where
  descend : s.Pairwise (· > ·)
  ne : ∀ x ∈ s, x.Nonempty
  sub : ↑(carrier s) ⊆ J

abbrev On (J : Face) := Cell J

variable {U : Set ℕ} {I J x : Face} {s t : Path}

lemma Cell.nil : Cell U [] := ⟨.nil, by simp, by simp [carrier]⟩

lemma Cell.mono (h : Cell U s) {V : Set ℕ} (le : U ⊆ V) : Cell V s :=
  { h with sub := h.sub.trans le }

lemma On.grow (h : On I s) (le : I ⊆ J) : On J s := h.mono le

lemma On.le (h : On J s) : carrier s ⊆ J := h.sub

lemma Cell.maximal (h : Cell U s) (hx : x ∈ s) : x ≤ carrier s := by
  cases s with
  | nil => simp at hx
  | cons =>
    rcases mem_cons.mp hx with rfl|hx
    · exact le_rfl
    · exact le_of_lt ((pairwise_cons.mp h.descend).1 x hx)

lemma Cell.narrow (h : Cell U s) (ts : t <+ s) : carrier t ⊆ carrier s := by
  cases t with
  | nil => exact Finset.empty_subset _
  | cons => exact h.maximal (ts.subset (mem_cons_self ..))

lemma Cell.shrink (h : Cell U s) (ts : t <+ s) : Cell U t :=
  ⟨h.descend.sublist ts, fun _ hm => h.ne _ (ts.subset hm),
    fun _ hi => h.sub (h.narrow ts hi)⟩

lemma Cell.carrier_ne (h : Cell U s) (hne : s ≠ []) : (carrier s).Nonempty := by
  cases s with
  | nil => contradiction
  | cons => exact h.ne _ (mem_cons_self ..)

lemma Cell.tail_smaller (h : Cell U (x :: s)) : carrier s < x := by
  cases s with
  | nil => exact Finset.empty_ssubset.mpr (h.ne x (mem_cons_self ..))
  | cons => exact (pairwise_cons.mp h.descend).1 _ (mem_cons_self ..)

lemma Cell.away (h : Cell U (x :: s)) : x ∉ s :=
  fun hm => lt_irrefl x ((pairwise_cons.mp h.descend).1 _ hm)

lemma Cell.bound (h : Cell U s) : len s ≤ (carrier s).card := by
  induction s with
  | nil => simp [len_nil]
  | cons _ _ ih =>
    rw [len_cons, carrier]
    have := ih (h.shrink (sublist_cons_self ..))
    have := Finset.card_lt_card h.tail_smaller
    omega

lemma On.length (h : On J s) : len s ≤ J.card :=
  h.bound.trans (Int.ofNat_le.mpr (Finset.card_le_card h.le))

lemma On.apex (h : On J s) (hj : J.Nonempty) (hn : J ∉ s) :
    On J (J :: s) :=
  ⟨pairwise_cons.mpr ⟨fun _ hx => lt_of_le_of_ne ((h.maximal hx).trans h.le)
      (fun e => hn (e ▸ hx)), h.descend⟩,
    fun _ hx => (mem_cons.mp hx).elim (fun e => e.symm ▸ hj) (h.ne _),
    fun _ hi => hi⟩

lemma On.starts (h : On J s) (hm : J ∈ s) : ∃ t, s = J :: t ∧ J ∉ t := by
  cases s with
  | nil => simp at hm
  | cons x s =>
    have : x = J := le_antisymm h.le (h.maximal hm)
    subst x
    exact ⟨_, rfl, h.away⟩

lemma On.erase {a} (h : On J s) (ha : a ∉ carrier s) : On (J.erase a) s :=
  { h with
    sub := fun _ hi => Finset.mem_erase.mpr
      ⟨fun e => ha (e ▸ hi), h.le hi⟩ }

lemma On.miss {a} (h : On (J.erase a) s) : a ∉ carrier s :=
  fun ha => Finset.notMem_erase _ _ (h.le ha)

abbrev Cochain (V : Type*) := Path → V

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- Alternating sum. -/
def δ (f : Cochain V) : Cochain V
  | [] => 0
  | x :: s => f s - δ (fun t => f (x :: t)) s

lemma δ_zero : δ (0 : Cochain V) = 0 := by
  funext s
  induction s with
  | nil => rw [δ]; rfl
  | cons _ _ ih =>
    rw [δ, Pi.zero_apply, show (fun t => (0 : Cochain V) (_ :: t)) = 0 from rfl, ih]
    exact sub_self _

lemma δ_sub (f g : Cochain V) : δ (f - g) = δ f - δ g := by
  funext s
  induction s generalizing f g with
  | nil => simp [δ]
  | cons x s ih =>
    rw [Pi.sub_apply, δ, δ, δ,
      show (fun t => (f - g) (x :: t)) = (fun t => f (x :: t)) - fun t => g (x :: t) from rfl,
      ih, Pi.sub_apply, Pi.sub_apply]
    exact sub_sub_sub_comm ..

lemma δ_add (f g : Cochain V) : δ (f + g) = δ f + δ g := by
  rw [← sub_eq_iff_eq_add, ← δ_sub, add_sub_cancel_right]

lemma square (f : Cochain V) : δ (δ f) = 0 := by
  funext s
  induction s generalizing f with
  | nil => rw [δ]; rfl
  | cons x s ih =>
    have e : (fun t => δ f (x :: t)) = f - δ (fun t => f (x :: t)) :=
      funext fun _ => by rw [δ]; rfl
    rw [δ, e, δ_sub, Pi.sub_apply, ih, Pi.zero_apply, sub_zero, sub_self, Pi.zero_apply]

lemma δ_map {F : Type*} [FunLike F V W] [AddMonoidHomClass F V W]
    (k : F) (f : Cochain V) : δ (fun t => k (f t)) s = k (δ f s) := by
  induction s generalizing f with
  | nil => simp [δ]
  | cons x s ih =>
    rw [δ, δ, map_sub, ih (fun t => f (x :: t))]

variable {f g : Cochain V}

lemma δ_prop (P : V → Prop) (zero : P 0) (sub : ∀ a b, P a → P b → P (a-b))
    (h : ∀ t, t <+ s → len t = len s - 1 → P (f t)) : P (δ f s) := by
  induction s generalizing f with
  | nil => rw [δ]; exact zero
  | cons _ _ ih =>
    rw [δ]
    rw [len_cons, add_sub_cancel_right] at h
    exact sub _ _ (h _ (sublist_cons_self ..) rfl)
      (ih fun _ ts e => h _ (ts.cons_cons _) (by rw [len_cons, e, sub_add_cancel]))

lemma δ_vanish (h : ∀ t, t <+ s → len t = len s - 1 → f t = 0) : δ f s = 0 :=
  δ_prop (· = 0) rfl (by simp) h

lemma δ_congr (h : ∀ t, t <+ s → len t = len s - 1 → f t = g t) :
    δ f s = δ g s := by
  rw [← sub_eq_zero, ← Pi.sub_apply, ← δ_sub]
  exact δ_vanish fun t ts e => sub_eq_zero.mpr (h t ts e)

/-- Primitive at an apex. -/
def apex (x : Face) (f : Cochain V) (s : Path) :=
  if x ∈ s then 0 else f (x :: s)

lemma apex_away (hne : x ∉ s) : δ (apex x f) s + apex x (δ f) s = f s := by
  rw [apex, ite_eq_right hne, δ]
  have : δ (apex x f) s = δ (fun t => f (x :: t)) s :=
    δ_congr fun _ ts _ => ite_eq_right (fun h => hne (ts.subset h))
  rw [this, add_sub_cancel]

lemma apex_eq (hne : x ∉ s) : δ (apex x f) (x :: s) = f (x :: s) := by
  rw [δ]
  have vanish : (fun t => apex x f (x :: t)) = 0 :=
    funext fun _ => ite_eq_left (mem_cons_self ..)
  rw [vanish, δ_zero, Pi.zero_apply, sub_zero, apex, ite_eq_right hne]

/-- On sublists of a fixed nonempty flag the augmented cochains contract (dual
exactness for the representable resolution). -/
lemma simplex_exact (h : Cell U (x :: s)) (p : ℤ)
    (coc : ∀ u, u <+ x :: s → len u = p + 1 → δ f u = 0)
    (sub : t <+ x :: s) (l : len t = p) :
    δ (apex x f) t = f t := by
  cases sub with
  | cons _ ts =>
    have ne := mt (fun hm => ts.subset hm) h.away
    exact (add_zero _).symm.trans (by
      have e : apex x (δ f) t = 0 :=
        (ite_eq_right ne).trans (coc _ (ts.cons_cons _) (by rw [len_cons, l]))
      rw [← e, apex_away ne])
  | cons_cons _ ts => exact apex_eq (fun hm => h.away (ts.subset hm))

end OAI.NumberTheory.Langlands.Hyper.Flags
