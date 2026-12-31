module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossLaws
public import OAI.NumberTheory.Langlands.LatticeModifications.Recipe
public import OAI.NumberTheory.Langlands.Quotients

/-!
# Euler ratios for the two contributions

Same-factor part of the exchange calculation. `Ledger`: target for
individual terms of the prescribed recipe. Cancellation identifies sum with
interchange.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fix.Ratio
open AG Finset Step Corr

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p]
variable {n : ℕ} {E : Type} (x y : Step n E) (t : Bool)

@[expose] public section

def weight : Fin n → Frac n E ℚ :=
  if x.down then z ℚ x.factor else -z ℚ x.factor

lemma weight_injective : Function.Injective (weight x) := by
  unfold weight
  split
  · exact z_injective _ _
  · intro i j h
    exact z_injective _ _ (neg_injective h)

/-- One-step Euler factor. -/
def full (i : Fin n) : Frac n E ℚ :=
  diffs (weight x) univ i

lemma full_ne (i : Fin n) : full x i ≠ 0 :=
  diffs_ne (weight_injective _) _ _

/-- The first of the two projective choices has only the singleton option
(literally “singleton-side construction”, allowing n=1 and n=2). -/
def thin : Bool :=
  (x.down == y.down) == t

/-- First choices. -/
def center (i : Fin n) : Finset (Fin n) :=
  if thin x y t then {i} else univ.erase i

/-- Second choices over first. -/
def fiber (i a : Fin n) : Finset (Fin n) :=
  insert a (center x y t i)ᶜ

/-- Euler factors of two projective choices. -/
def basePrice (i a b : Fin n) : Frac n E ℚ :=
  diffs (weight y) (center x y t i) a * diffs (weight y) (fiber x y t i a) b

/-- Last label on target from the three others. -/
def fourth (i j k : Fin n) : Fin n :=
  if j = k then i else if x.down = y.down then j else k

/-- Matrix entry contributed by one fixed pair.
Numerator: Euler of target chain (y then x).
Denominator: Euler of three-stage tower (x, then y center, then y fiber). -/
def entry (i j k l : Fin n) : Frac n E ℚ :=
  let a := if t then k else j
  let b := if t then j else k
  if a ∈ center x y t i ∧ b ∈ fiber x y t i a ∧ fourth x y i j k = l then
    full y k * full x l / (full x i * basePrice x y t i a b)
  else 0

/-- Ranks of first projective stage; second has rank linked to other center. -/
def width : ℕ := if t then Recipe.h x y else n - Recipe.h x y

/-- Which zero section cuts out the term. -/
def cut (t : Bool) : Bool := if t then !y.down else y.down

variable {x y}

/-- Label of one fixed step by its coordinate. -/
def mark (hx : x.rank = 1) (i : Fin n) : x.Idx := ⟨{i}, by rw [card_singleton, hx]⟩

/-- Label of a fixed two-step chain. -/
def path (hx : x.rank = 1) (hy : y.rank = 1) (i j : Fin n) : Idxs [x,y] :=
  Idxs.join [x] [y] (Idxs.singleton _ (mark hx i), Idxs.singleton _ (mark hy j))

variable (p K)
    (n E) [Finite E] [ChowBM K] [Biv (Space K)] [Orientation K]
    [ChainOrientation p K n E] [CorrMatrix p K n E]

class Ledger : Prop where
  loc_term {x y : Step n E} (hx : x.rank = 1) (hy : y.rank = 1)
      (hf : x.factor = y.factor) (t : Bool)
      {c : Corr p K [x,y] [y,x]} (hc : c.HasDegree 0)
      (hterm : Recipe.Term c (cut y t) t (width x y t) (width x y (!t) + 1))
      (i j k l : Fin n) :
    loc c (path hy hx k l) (path hx hy i j) = entry x y t i j k l

end

section
variable {x y}

public lemma mark_bijective (hx : x.rank = 1) : Function.Bijective (mark hx) := by
  refine ⟨fun _ _ e => singleton_inj.mp (congrArg Subtype.val e), ?_⟩
  rintro ⟨s,hs⟩
  obtain ⟨i,rfl⟩ := card_eq_one.mp (hs.trans hx)
  exact ⟨i,rfl⟩

public lemma path_eq (hx : x.rank = 1) (hy : y.rank = 1) (i j i' j' : Fin n) :
    path hx hy i j = path hx hy i' j' ↔ i = i' ∧ j = j' := by
  simp [path, (mark_bijective hx).1.eq_iff, (mark_bijective hy).1.eq_iff]

public lemma via_path (hx : x.rank = 1) (hy : y.rank = 1) (a : Idxs [x,y]) :
    ∃ i j, path hx hy i j = a := by
  obtain ⟨⟨b,c⟩, rfl⟩ := (Idxs.join [x] [y]).surjective a
  obtain ⟨i,rfl⟩ := ((Idxs.singleton x).surjective.comp (mark_bijective hx).2) b
  obtain ⟨j,rfl⟩ := ((Idxs.singleton y).surjective.comp (mark_bijective hy).2) c
  exact ⟨i,j,rfl⟩

public lemma factor_mark (hx : x.rank = 1) (i : Fin n) :
    factor (z ℚ) x (mark hx i) = full x i := by
  have h : ({i} : Finset _)ᶜ = univ.erase i := by ext; simp
  unfold factor eg full diffs weight
  rw [show (mark hx i).1 = {i} from rfl, prod_singleton, h]
  split
  · exact one_mul _
  · have e : x.dim = (univ.erase i).card := by simp [dim,hx]
    rw [e, ← prod_const, ← prod_mul_distrib]
    simp [sub_eq_add_neg, add_comm]

public lemma path_total (hx : x.rank = 1) (hy : y.rank = 1) (i j : Fin n) :
    total (z ℚ) (path hx hy i j) = full x i * full y j := by
  erw [path, total_join, total_singleton, total_singleton, factor_mark, factor_mark]

end

public lemma center_not (i) : center x y (!t) i = (center x y t i)ᶜ := by
  rw [center, center]
  have e : thin x y (!t) = !(thin x y t) := by
    cases t <;> simp [thin]
  rw [e]
  cases thin x y t <;> ext <;> simp

public lemma center_card (i) : (center x y t i).card = width x y t := by
  have := x.rank_pos.trans_le x.rank_le
  by_cases h : x.down = y.down <;> cases t <;>
    simp [width, center, Recipe.h, thin, h, Nat.sub_sub_self this]

public lemma fiber_card {i a} (h : a ∈ center x y t i) :
    (fiber x y t i a).card = width x y (!t) + 1 := by
  rw [fiber, card_insert_of_notMem (notMem_compl.mpr h), ← center_not, center_card]

lemma price_diag {i a} (h : a ∈ center x y t i) : basePrice x y t i a a = full y a := by
  unfold basePrice diffs fiber full diffs
  rw [erase_insert (notMem_compl.mpr h), ← prod_union]
  · congr 1
    ext b
    by_cases e : b = a
    · simp [e,h]
    · simp [e, em]
  · exact disjoint_left.mpr fun _ hb hc => (mem_compl.mp hc) (mem_erase.mp hb).2

lemma price_fiber {i a b} (ha : a ∈ center x y t i) (hne : a ≠ b) :
    diffs (weight y) (fiber x y t i a) b =
      (weight y b - weight y a) * diffs (weight y) (center x y (!t) i) b := by
  rw [diffs, fiber, erase_insert_of_ne hne, prod_insert, center_not]
  · rfl
  · exact fun h => mem_compl.mp (mem_of_mem_erase h) ha

lemma price_cancel {i a b} (ha : a ∈ center x y t i) (hb : b ∈ center x y (!t) i) :
    basePrice x y t i a b = -basePrice x y (!t) i b a := by
  have h : a ≠ b := by
    rw [center_not] at hb
    exact ne_of_mem_of_not_mem ha (mem_compl.mp hb)
  rw [basePrice, basePrice, price_fiber x y t ha h, price_fiber x y _ hb h.symm, Bool.not_not,
    ← neg_sub (weight y a), neg_mul, mul_neg, neg_inj]
  ac_rfl

lemma entry_diag (i j l) :
    entry x y t i j j l = if j ∈ center x y t i ∧ l = i then 1 else 0 := by
  simp only [entry, ite_self, fiber, mem_insert_self, true_and, fourth, ↓reduceIte,
    eq_comm (a := i) (b := l)]
  split
  next h =>
    rw [h.2, mul_comm, price_diag _ _ _ h.1, div_self]
    exact mul_ne_zero (full_ne _ _) (full_ne _ _)
  rfl

lemma off_mem {i a b} (hne : a ≠ b) :
    b ∈ fiber x y t i a ↔ b ∈ center x y (!t) i := by
  rw [fiber, mem_insert, center_not, or_iff_right hne.symm]

public lemma entry_add (i j k l) :
    entry x y true i j k l + entry x y false i j k l =
      if k = j ∧ l = i then 1 else 0 := by
  by_cases h : k = j
  · subst k
    rw [entry_diag, entry_diag]
    have e := center_not x y true i
    change center x y false i = _ at e
    by_cases h : j ∈ center x y true i <;> simp [e,h]
  · simp only [entry, Bool.false_eq_true, ↓reduceIte, off_mem x y _ h,
      off_mem x y _ (Ne.symm h), Bool.not_false, Bool.not_true,
      and_left_comm (a := j ∈ _) (b := k ∈ _), h, false_and]
    split
    next hw =>
      rw [price_cancel x y true hw.1 hw.2.1, Bool.not_true, mul_neg, div_neg, neg_add_cancel]
    exact zero_add _

variable {x y}
variable
    [Finite E] [ChowBM K] [Biv (Space K)] [Orientation K]
    [ChainOrientation p K n E] [CorrMatrix p K n E]
    [Ledger p K n E]

public theorem loc_sum (hx : x.rank = 1) (hy : y.rank = 1)
    (hf : x.factor = y.factor)
    {c : Corr p K [x,y] [y,x]} (hc : Recipe.Sum c)
    (a : Idxs [x,y]) (b : Idxs [y,x]) :
    loc c b a = if b = swap2 x y a then 1 else 0 := by
  obtain ⟨r,s,tr,ts,dr,ds,-,rfl⟩ := hc
  obtain ⟨i,j,rfl⟩ := via_path hx hy a
  obtain ⟨k,l,rfl⟩ := via_path hy hx b
  have e : swap2 x y (path hx hy i j) = path hy hx j i := swap2_join x y _ _
  rw [map_add, Matrix.add_apply,
    Ledger.loc_term hx hy hf true dr tr, Ledger.loc_term hx hy hf false ds ts,
    entry_add, e]
  simp only [path_eq]

end OAI.NumberTheory.Langlands.LatticeModifications.Fix.Ratio
