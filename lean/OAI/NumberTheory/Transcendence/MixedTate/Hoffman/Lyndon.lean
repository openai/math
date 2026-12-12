module

public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Defs
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Lyndon factorization and the Hoffman weights

We need existence of descending factorization (to compare dimensions), not
uniqueness. Also we need a Lyndon-bracketing split respecting whether the
word has one or multiple threes. We give the resulting dimension
comparison in a reusable form: if the weight spaces defined by Hoffman
spans are multiplicative, and a family of numerical values indexed by
Lyndon words is algebraically independent up to a given weight, we
can express every Hoffman value up to that weight by a homogeneous
polynomial. With independence in all weights this also gives the
linear independence of the whole Hoffman family at once.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

variable {u v w : List Bool}

@[simp] theorem digit_false : digit false = 3 := rfl
@[simp] theorem digit_true : digit true = 2 := rfl

theorem digit_ge (b : Bool) : 2 ≤ digit b := by cases b <;> simp

@[simp] theorem digits_nil : digits [] = [] := rfl
@[simp] theorem digits_cons (b : Bool) (w : List Bool) :
    digits (b :: w) = digit b :: digits w := rfl
@[simp] theorem digits_append (u v : List Bool) :
    digits (u ++ v) = digits u ++ digits v := List.map_append
@[simp] theorem digits_length (w : List Bool) : (digits w).length = w.length :=
  by simp [digits]

theorem admissible_digits (w : List Bool) : Admissible (digits w) := by
  have ge : ∀ n ∈ digits w, 2 ≤ n := by
    intro n h
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    exact digit_ge _
  exact ⟨fun n hn => lt_of_lt_of_le (by decide) (ge n hn),
    fun n hn => ge n (List.mem_of_getLast? hn)⟩

@[simp] theorem weight_nil : weight [] = 0 := rfl
@[simp] theorem weight_cons (b : Bool) (w : List Bool) :
    weight (b :: w) = digit b + weight w := by simp [weight]
@[simp] theorem weight_append (u v : List Bool) : weight (u ++ v) = weight u + weight v := by
  simp [weight]

theorem weight_formula (w : List Bool) :
    weight w = 2 * w.length + w.count false := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b <;> simp [ih] <;> omega

theorem length_le_weight (w : List Bool) : w.length ≤ weight w := by
  rw [weight_formula]; omega

theorem weight_ge_two (h : w ≠ []) : 2 ≤ weight w := by
  have := List.length_pos_iff.mpr h
  rw [weight_formula]; omega

theorem not_prefix_of_wt (hw : weight u = weight v) (hne : u ≠ v) :
    ¬ u <+: v := by
  rintro ⟨s,rfl⟩
  have : s = [] := by
    by_contra hn
    rw [weight_append] at hw
    exact absurd (weight_ge_two hn) (by omega)
  subst s; simp at hne

theorem lt_after_prefix (u : List Bool) :
    u ++ v < u ++ w ↔ v < w := by
  induction u with
  | nil => simp
  | cons _ _ ih => simp [ih]

theorem lt_append_left_of_not_prefix (h : u < v) (hp : ¬ u <+: v) (w : List Bool) :
    u ++ w < v := by
  induction u generalizing v with
  | nil => simp at hp
  | cons a u ih =>
    cases v with
    | nil => exact (asymm (List.nil_lt_cons a u) h).elim
    | cons b v =>
      rw [List.cons_append, List.cons_lt_cons_iff]
      rcases List.cons_lt_cons_iff.mp h with h | ⟨rfl,h'⟩
      · left; exact h
      · right
        refine ⟨rfl, ih h' ?_⟩
        simpa using hp

theorem Lyndon.append_lt (hv : Lyndon v) (hu : u ≠ []) (h : u < v) :
    u ++ v < v := by
  by_cases hp : u <+: v
  · obtain ⟨s,rfl⟩ := hp
    have hs : s ≠ [] := by rintro rfl; simp at h
    rw [lt_after_prefix]
    refine hv.2 s hs ?_ (List.suffix_append _ _)
    simpa using hu
  exact lt_append_left_of_not_prefix h hp v

/-- A least nonempty suffix. -/
private theorem least_suffix (base : List Bool) (hb : base ≠ []) :
    ∃ v, v <:+ base ∧ Lyndon v ∧ ∀ u, u <:+ base → u ≠ [] → v ≤ u := by
  let S := base.tails.toFinset.erase []
  have mem (v) : v ∈ S ↔ v ≠ [] ∧ v <:+ base := by simp [S]
  let v := S.min' (by exact ⟨base, (mem _).mpr ⟨hb, List.suffix_refl _⟩⟩)
  have hv := (mem v).mp (Finset.min'_mem _ _)
  have least (u) (hs : u <:+ base) (hu : u ≠ []) : v ≤ u :=
    Finset.min'_le _ _ ((mem u).mpr ⟨hu, hs⟩)
  exact ⟨v, hv.2, ⟨hv.1, fun u hn hne hs =>
    lt_of_le_of_ne (least u (hs.trans hv.2) hn) hne.symm⟩, least⟩

theorem le_append (u v : List Bool) : u ≤ u ++ v := by
  cases v with
  | nil => simp
  | cons a v =>
    have := (lt_after_prefix u).mpr (List.nil_lt_cons a v)
    simpa using this.le

abbrev Ly := {w : List Bool // Lyndon w}

/-- Descending factorization, also tracking a lower bound on factors. -/
private theorem exists_desc_aux (w : List Bool) (t : List Bool)
    (ht : ∀ v, v <:+ w → v ≠ [] → t ≤ v) :
    ∃ ws : List Ly, ws.Pairwise (· ≥ ·) ∧ (∀ x ∈ ws, t ≤ x.1) ∧
      ws.flatMap Subtype.val = w := by
  by_cases hw : w = []
  · exact ⟨[], by simp [hw]⟩
  obtain ⟨v, hsv, hv, least⟩ := least_suffix w hw
  have tv := ht v hsv hv.1
  obtain ⟨p,hp⟩ := hsv
  have hleast (u) (hs : u <:+ p) (hu : u ≠ []) : v ≤ u := by
    by_contra! hl
    exact not_lt_of_ge
      (least (u ++ v) (by rw [← hp]; obtain ⟨a,rfl⟩ := hs; exact ⟨a,(List.append_assoc ..).symm⟩)
        (List.append_ne_nil_of_right_ne_nil _ hv.1))
      (hv.append_lt hu hl)
  have dec : p.length < w.length := by
    rw [← hp]
    simpa using List.length_pos_iff.mpr hv.1
  obtain ⟨ws, hsorted, lower, rfl⟩ := exists_desc_aux p v hleast
  refine ⟨ws ++ [⟨v,hv⟩], ?_, ?_, by simpa using hp⟩
  · refine List.pairwise_append.mpr ⟨hsorted, by simp, ?_⟩
    intro a ha b hb
    obtain rfl := List.mem_singleton.mp hb
    exact lower a ha
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact tv.trans (lower x hx)
    obtain rfl := List.mem_singleton.mp hx
    exact tv
termination_by w.length

theorem exists_desc (w : List Bool) :
    ∃ ws : List Ly, ws.Pairwise (· ≥ ·) ∧ ws.flatMap Subtype.val = w := by
  obtain ⟨ws, hws, -, hflat⟩ := exists_desc_aux w [] (fun v _ _ => le_append [] v)
  exact ⟨ws, hws, hflat⟩

theorem Lyndon_singleton (b : Bool) : Lyndon [b] := by
  refine ⟨by simp, ?_⟩
  intro v hn hne hs
  exact False.elim (hne (hs.eq_of_length_le (List.length_pos_iff.mpr hn)))

theorem Lyndon.starts_three (hw : Lyndon w) (hn : w ≠ [true]) :
    ∃ u, w = false :: u := by
  rcases w with _ | ⟨(_|_),u⟩
  · exact (hw.1 rfl).elim
  · exact ⟨_,rfl⟩
  have hu : u ≠ [] := by rintro rfl; exact hn rfl
  obtain ⟨v,b,rfl⟩ : ∃ (v : List Bool) (b : Bool), u = v ++ [b] := by
    exact ⟨u.dropLast, u.getLast hu, (List.dropLast_append_getLast hu).symm⟩
  have h := hw.2 [b] (by simp) (by simp)
    (by exact ⟨true :: v,rfl⟩)
  rw [List.cons_lt_cons_iff] at h
  rcases h with h | ⟨_,h⟩
  · cases b <;> contradiction
  exact (not_lt_of_ge (le_append [] _) h).elim

theorem Lyndon.has_three (hw : Lyndon w) (hn : w ≠ [true]) :
    0 < w.count false := by
  obtain ⟨u,rfl⟩ := hw.starts_three hn
  simp

/-- Split a multi-three Lyndon word, retaining a three on each side.
Use the least suffix of the tail as right factor. -/
theorem Lyndon.split (hw : Lyndon w) (h : 2 ≤ w.count false) :
    ∃ u v, w = u ++ v ∧ Lyndon u ∧ Lyndon v ∧ u ≠ [true] ∧ v ≠ [true] ∧
      u ++ v < v ++ u := by
  obtain ⟨s,rfl⟩ := hw.starts_three (by rintro rfl; simp at h)
  have fm : false ∈ s := List.count_pos_iff.mp (by simpa using h)
  obtain ⟨v,hvs,hv,least⟩ := least_suffix s (List.ne_nil_of_mem fm)
  have nev : v ≠ false :: s := fun he => by
    have := hvs.length_le
    simp [he] at this
  have hlt := hw.2 v hv.1 nev (hvs.trans (List.suffix_cons ..))
  have vt : v ≠ [true] := by
    rintro rfl
    obtain ⟨p,t,e⟩ := List.append_of_mem fm
    exact not_lt_of_ge (least (false :: t) ⟨p,e.symm⟩ (by simp))
      (List.cons_lt_cons_iff.mpr (.inl (by decide)))
  obtain ⟨r,rfl⟩ := hvs
  let u := false :: r
  refine ⟨u,v,rfl,?_,hv,by simp [u],vt,hlt.trans_le (le_append v u)⟩
  refine ⟨by simp [u], ?_⟩
  intro b bn bne hbs
  by_contra! bu
  have bv : b < v := lt_of_le_of_lt (bu.trans (le_append u v)) hlt
  have hbs' : b <:+ r := by
    rcases hbs with ⟨(_ | ⟨a,p⟩),hbs⟩
    · exact (bne hbs).elim
    exact ⟨p,(List.cons.inj hbs).2⟩
  have sf : b ++ v <:+ r ++ v := by
    obtain ⟨p,e⟩ := hbs'
    rw [← e]
    exact ⟨p,(List.append_assoc ..).symm⟩
  exact not_lt_of_ge (least _ sf (List.append_ne_nil_of_right_ne_nil _ hv.1))
    (hv.append_lt bn bv)

/-- The Lyndon word `3` followed by `k` twos. -/
def singleThree (k : ℕ) : List Bool :=
  false :: List.replicate k true

theorem singleThree_succ (k : ℕ) :
    singleThree (k+1) = singleThree k ++ [true] := by
  rw [singleThree, List.replicate_succ']
  rfl

@[simp] theorem singleThree_count (k : ℕ) :
    (singleThree k).count false = 1 := by
  simp [singleThree, List.count_replicate]

@[simp] theorem singleThree_weight (k : ℕ) :
    weight (singleThree k) = 2 * k + 3 := by
  rw [weight_formula, singleThree_count, singleThree, List.length_cons, List.length_replicate]
  omega

theorem singleThree_injective : Function.Injective singleThree := by
  intro k l h
  simpa using congrArg weight h

theorem singleThree_lyndon (k : ℕ) : Lyndon (singleThree k) := by
  refine ⟨by simp [singleThree], ?_⟩
  rintro (_|⟨b,v⟩) hn hne h
  · exact (hn rfl).elim
  have sf : b :: v <:+ List.replicate k true := by
    rcases h with ⟨(_ | ⟨a,p⟩),he⟩
    · exact (hne he).elim
    exact ⟨p,(List.cons.inj he).2⟩
  have bt : b = true := (List.mem_replicate.mp (sf.subset (by simp : b ∈ b :: v))).2
  rw [bt, singleThree]
  exact List.cons_lt_cons_iff.mpr (.inl (by decide))

theorem Lyndon.cases (hw : Lyndon w) :
    w = [true] ∨ (∃ k, w = singleThree k) ∨ 2 ≤ w.count false := by
  by_cases he : w = [true]
  · left; exact he
  right
  obtain ⟨t,rfl⟩ := hw.starts_three he
  by_cases fm : false ∈ t
  · right; simpa using List.count_pos_iff.mpr fm
  left
  refine ⟨t.length, ?_⟩
  rw [singleThree, List.cons.injEq]
  refine ⟨rfl, List.eq_replicate_length.mpr ?_⟩
  rintro (_|_) h
  · exact (fm h).elim
  · rfl

def twoLetter : Ly := ⟨[true], Lyndon_singleton true⟩

def oneThree (k : ℕ) : Ly := ⟨singleThree k, singleThree_lyndon k⟩

def Multi.ly (w : Multi) : Ly := ⟨w.1, w.2.1⟩

def generatorLy : Option (ℕ ⊕ Multi) → Ly
  | none => twoLetter
  | some (.inl k) => oneThree k
  | some (.inr w) => w.ly

theorem weight_generatorLy (g : Option (ℕ ⊕ Multi)) :
    weight (generatorLy g).1 = generatorsWeight g := by
  rcases g with _ | (k | w)
  · rfl
  · exact singleThree_weight _
  · rfl

theorem oneThree_ne_two (k : ℕ) : oneThree k ≠ twoLetter := by
  simp [oneThree, singleThree, twoLetter]

theorem Multi.ne_two (w : Multi) : w.ly ≠ twoLetter := by
  intro h
  have ge : 2 ≤ w.ly.1.count false := w.2.2
  simp [h, twoLetter] at ge

theorem Multi.ne_oneThree (w : Multi) (k : ℕ) : w.ly ≠ oneThree k := by
  intro h
  have ge : 2 ≤ w.ly.1.count false := w.2.2
  simp [h, oneThree] at ge

theorem generatorLy_bijective : Function.Bijective generatorLy := by
  constructor
  · rintro (_ | (k | w)) (_ | (l | v)) h
    · rfl
    · exact (oneThree_ne_two l h.symm).elim
    · exact (v.ne_two h.symm).elim
    · exact (oneThree_ne_two k h).elim
    · have h' : singleThree k = singleThree l := congrArg Subtype.val h
      rw [singleThree_injective h']
    · exact (v.ne_oneThree k h.symm).elim
    · exact (w.ne_two h).elim
    · exact (w.ne_oneThree l h).elim
    · have h' : w.val = v.val := congrArg (fun l : Ly => l.val) h
      rw [Subtype.ext h']
  · rintro ⟨w,hw⟩
    rcases hw.cases with rfl | ⟨k,rfl⟩ | h
    · exact ⟨none, rfl⟩
    · exact ⟨some (.inl k), rfl⟩
    · exact ⟨some (.inr ⟨w,hw,h⟩), rfl⟩

def lyEquiv : Option (ℕ ⊕ Multi) ≃ Ly :=
  Equiv.ofBijective generatorLy generatorLy_bijective

theorem length_eq_finite (α : Type*) [Finite α] (n : ℕ) :
    {l : List α | l.length = n}.Finite := by
  let := Fintype.ofFinite α
  rw [Set.finite_coe_iff.symm]
  exact (inferInstance : Finite (List.Vector α n))

theorem length_le_finite (α : Type*) [Finite α] (n : ℕ) :
    {l : List α | l.length ≤ n}.Finite :=
  ((Set.finite_le_nat n).biUnion (fun i _ => length_eq_finite α i)).subset
    (fun l h => Set.mem_iUnion₂_of_mem (i := l.length) (j := h) rfl)

theorem weight_le_finite (n : ℕ) : {w | weight w ≤ n}.Finite :=
  (length_le_finite Bool n).subset (fun w h => (length_le_weight w).trans h)

abbrev HWords (n : ℕ) := {w : List Bool // weight w = n}

instance (n : ℕ) : Finite (HWords n) :=
  Set.finite_coe_iff.mpr ((weight_le_finite n).subset
    (show {w | weight w = n} ⊆ _ from fun _ h => Eq.le h))

open PowerSeries in
theorem card_hwords (n : ℕ) :
    (Nat.card (HWords n) : ℚ) = coeff n ((1 - X ^ 2 - X ^ 3 : PowerSeries ℚ)⁻¹) := by
  let S (n : ℕ) := {w | weight w = n}
  rw [show Nat.card (HWords n) = (S n).ncard from Nat.card_coe_set_eq ..]
  let P := ((1 - X ^ 2 - X ^ 3 : PowerSeries ℚ)⁻¹)
  change _ = coeff n P
  induction n using Nat.strong_induction_on with
  | h n ih =>
  have hp : (1 - X^2 - X^3) * P = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  replace hp := congrArg (coeff n) hp
  rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, coeff_X_pow_mul',
      coeff_X_pow_mul', coeff_one] at hp
  by_cases hn : n = 0
  · subst n
    have : S 0 = {[]} := by
      ext w; cases w with
      | nil => simp [S]
      | cons a w =>
        have := weight_ge_two (by simp : a :: w ≠ [])
        simp only [S, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact iff_of_false (by omega) (by simp)
    rw [this, Set.ncard_singleton]
    simpa using hp.symm
  rw [ite_eq_right hn] at hp
  let T (b : Bool) := List.cons b '' {w | digit b + weight w = n}
  have tfin (b) : (T b).Finite :=
    (((weight_le_finite n).subset (show {w | digit b + weight w = n} ⊆ _ by
      simp only [Set.subset_def, Set.mem_ofPred_eq]
      omega))).image _
  have card (b) : ((T b).ncard : ℚ) =
      if digit b ≤ n then coeff (n - digit b) P else 0 := by
    rw [show (T b).ncard = {w | digit b + weight w = n}.ncard from
      Set.InjOn.ncard_image (fun _ _ _ _ h => (List.cons.inj h).2)]
    split
    · rw [show {w | digit b + weight w = n} = S (n - digit b) from
        Set.ext (by simp only [S,Set.mem_ofPred_eq]; omega)]
      exact ih _ (by have := digit_ge b; omega)
    rw [show {w | digit b + weight w = n} = ∅ from Set.ext (by intro; simp; omega)]
    simp
  have union : S n = T true ∪ T false := by
    ext w
    rcases w with (_ | ⟨(_|_),w⟩) <;> simp [T, S, Ne.symm hn]
  have disj : Disjoint (T true) (T false) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨w,_,rfl⟩ ⟨w',_,h⟩
    cases h
  rw [union, Set.ncard_union_eq disj (tfin _) (tfin _), Nat.cast_add, card, card,
      digit_true, digit_false]
  linear_combination -hp

section count

variable {I : Type*} {n : ℕ}

abbrev Exponents (d : I → ℕ) (n : ℕ) :=
  {a : I →₀ ℕ // Finsupp.weight d a = n}

private theorem liftWords
    (π : I → Ly) (hsurj : ∀ x : Ly, weight x.1 ≤ n → ∃ i, π i = x)
    (ws : List Ly) (hn : weight (ws.flatMap Subtype.val) ≤ n) :
    ∃ is : List I, is.map π = ws := by
  induction ws with
  | nil => exact ⟨[], rfl⟩
  | cons w ws ih =>
    rw [List.flatMap_cons, weight_append] at hn
    obtain ⟨i, rfl⟩ := hsurj w (by omega)
    obtain ⟨is,rfl⟩ := ih (by omega)
    exact ⟨i :: is, rfl⟩

/-- There are at least as many monomials in Lyndon-indexed variables as
Hoffman words of equal weight. Only variables up to that weight are needed. -/
theorem count_lower (d : I → ℕ)
    (π : I → Ly) (hw : ∀ i, weight (π i).1 = d i)
    (hsurj : ∀ x : Ly, weight x.1 ≤ n → ∃ i, π i = x) :
    Nonempty (HWords n ↪ Exponents d n) := by
  classical
  have decomp (w : HWords n) : ∃ is : List I,
      (is.map π).Pairwise (· ≥ ·) ∧ (is.map π).flatMap Subtype.val = w.1 := by
    obtain ⟨ws, sorted, e⟩ := exists_desc w.1
    obtain ⟨is,rfl⟩ := liftWords π hsurj ws (by rw [e, w.2])
    exact ⟨is, sorted, e⟩
  choose dec sorted flat using decomp
  have degree (is : List I) :
      Finsupp.weight d (Multiset.toFinsupp is) =
        weight ((is.map π).flatMap Subtype.val) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [show (↑(i :: is) : Multiset I) = {i} + (is : Multiset I) by rfl,
        map_add, map_add, ih, List.map_cons, List.flatMap_cons, weight_append, hw]
      simp [Finsupp.weight_single]
  refine ⟨⟨fun w => ⟨Multiset.toFinsupp (dec w), by rw [degree, flat, w.2]⟩, ?_⟩⟩
  intro u v h
  have e : (dec u : Multiset I) = ↑(dec v) :=
    Multiset.toFinsupp.injective (congrArg Subtype.val h)
  have perm := (Multiset.coe_eq_coe.mp e).map π
  have map_eq := perm.eq_of_pairwise' (sorted u) (sorted v)
  exact Subtype.ext (by rw [← flat u, ← flat v, map_eq])

end count

section hilbert

variable {I : Type*} {E : Type*} [Field E] [Algebra E ℂ]

def monomial (g : I → ℂ) (a : I →₀ ℕ) : ℂ :=
  a.prod (fun i k => g i ^ k)

theorem monomials_independent {g : I → ℂ} (hai : AlgebraicIndependent E g) :
    LinearIndependent E (monomial g) := by
  rw [show monomial g =
      (MvPolynomial.aeval (R:=E) g).toLinearMap ∘ (MvPolynomial.basisMonomials I E)
    by funext a; simp [monomial, MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial]]
  exact (MvPolynomial.basisMonomials I E).linearIndependent.map' _
    (LinearMap.ker_eq_bot.mpr hai)

def hoffSpan (E : Type*) [Field E] [Algebra E ℂ] (n : ℕ) :=
  Submodule.span E (Set.range (fun w : HWords n => hoffman w.val))

theorem mem_hoffSpan (w : List Bool) :
    hoffman w ∈ hoffSpan E (weight w) :=
  Submodule.subset_span (Set.mem_range.mpr ⟨⟨w,rfl⟩,rfl⟩)

/-- Multiplicativity of the weight spaces. -/
structure HoffMul (E : Type*) [Field E] [Algebra E ℂ] : Prop where
  one : 1 ∈ hoffSpan E 0
  mul {m n : ℕ} {x y : ℂ} : x ∈ hoffSpan E m → y ∈ hoffSpan E n →
    x*y ∈ hoffSpan E (m+n)

variable {d : I → ℕ} {g : I → ℂ}

theorem HoffMul.monomial_mem (hm : HoffMul E)
    (hg : ∀ i, g i ∈ hoffSpan E (d i)) (a : I →₀ ℕ) :
    monomial g a ∈ hoffSpan E (Finsupp.weight d a) := by
  induction a using Finsupp.induction_linear with
  | zero => simpa [monomial] using hm.one
  | add x y hx hy =>
      rw [map_add, monomial, Finsupp.prod_add_index' (by simp) (by simp [pow_add])]
      exact hm.mul hx hy
  | single i n =>
      have he : g i ^ n ∈ hoffSpan E (n * d i) := by
        induction n with
        | zero => simpa using hm.one
        | succ n ih => simpa [pow_succ, Nat.succ_mul] using hm.mul ih (hg i)
      simpa [monomial, Finsupp.weight_single] using he

private theorem same_count {J : Type*} [Finite J] (x y : J → ℂ)
    (hle : Submodule.span E (Set.range x) ≤ Submodule.span E (Set.range y))
    (hli : LinearIndependent E x) :
    LinearIndependent E y ∧ Submodule.span E (Set.range x) = Submodule.span E (Set.range y) := by
  let := Fintype.ofFinite J
  let := Module.Finite.span_of_finite E (Set.finite_range y)
  have hj := linearIndependent_iff_card_eq_finrank_span.mp hli
  have hy : LinearIndependent E y := linearIndependent_iff_card_le_finrank_span.mpr
    (hj.trans_le (Submodule.finrank_mono hle))
  have hy' := linearIndependent_iff_card_eq_finrank_span.mp hy
  exact ⟨hy, Submodule.eq_of_le_of_finrank_le hle (hy'.symm.trans hj).le⟩

/-- Equality in a given weight by counting. The hypothesis need not give
generators of weight any higher. -/
theorem span_monomials (hm : HoffMul E) (n : ℕ)
    (hg : ∀ i, g i ∈ hoffSpan E (d i))
    (hai : AlgebraicIndependent E g)
    (π : I → Ly) (hw : ∀ i, weight (π i).1 = d i)
    (hsurj : ∀ x : Ly, weight x.1 ≤ n → ∃ i, π i = x) :
    hoffSpan E n = Submodule.span E
      (Set.range (fun a : Exponents d n => monomial g a.1)) := by
  obtain ⟨e⟩ := count_lower d π hw hsurj
  have mem (a : Exponents d n) : monomial g a.1 ∈ hoffSpan E n := by
    simpa only [a.2] using hm.monomial_mem hg a.1
  apply le_antisymm
  · have h := same_count (E := E)
      (fun w : HWords n => monomial g (e w).1)
      (fun w => hoffman w.1)
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr (fun w => mem (e w))))
      ((monomials_independent hai).comp _ (Subtype.val_injective.comp e.injective))
    rw [hoffSpan, ← h.2]
    exact Submodule.span_mono (Set.range_subset_iff.mpr (fun w => ⟨e w,rfl⟩))
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr mem)

/-- Linear independence via counting with all weights at once. -/
theorem hoffman_independent (hm : HoffMul E)
    (hg : ∀ i, g i ∈ hoffSpan E (d i))
    (hai : AlgebraicIndependent E g)
    (π : I → Ly) (hw : ∀ i, weight (π i).1 = d i)
    (hsurj : Function.Surjective π) :
    LinearIndependent E hoffman := by
  let e (m) := Classical.choice (count_lower (n:=m) d π hw (fun x _ => hsurj x))
  let k (w) := (e (weight w) ⟨w, rfl⟩).1
  have kw (w) : Finsupp.weight d (k w) = weight w := (e _ ⟨w,rfl⟩).2
  have ke (w) (n) (h : weight w = n) : k w = (e n ⟨w,h⟩).1 := by subst n; rfl
  have kinj : Function.Injective k := by
    intro u v h
    have huv : weight u = weight v := by rw [← kw u, ← kw v, h]
    rw [ke u _ huv, ke v _ rfl] at h
    have : (⟨u,huv⟩ : HWords _) = ⟨v,rfl⟩ :=
      (e _).injective (Subtype.ext h)
    exact congrArg Subtype.val this
  let S (n) := {w | weight w ≤ n}
  have hs : Monotone S := fun _ _ h _ hx => le_trans hx h
  rw [← linearIndepOn_univ_iff, show Set.univ = ⋃ n, S n by
    ext; simp [S]; exact ⟨_,le_rfl⟩]
  apply linearIndepOn_iUnion_of_directed hs.directed_le
  intro n
  let : Finite (S n) := Set.finite_coe_iff.mpr (weight_le_finite n)
  have mem (w : S n) : monomial g (k w.1) ∈
      Submodule.span E (Set.range (fun v : S n => hoffman v.1)) := by
    have := hm.monomial_mem hg (k w.1)
    rw [kw] at this
    refine Submodule.span_mono (Set.range_subset_iff.mpr ?_) this
    intro v
    exact ⟨⟨v.1, v.2.trans_le w.2⟩, rfl⟩
  exact (same_count _ _
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr mem))
    ((monomials_independent hai).comp _ (kinj.comp Subtype.val_injective))).1

theorem prod_span_mem {S T : Set ℂ} {U : Submodule E ℂ}
    (h : ∀ x ∈ S, ∀ y ∈ T, x*y ∈ U)
    {x y : ℂ} (hx : x ∈ Submodule.span E S) (hy : y ∈ Submodule.span E T) :
    x*y ∈ U := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem => exact h _ ‹_› _ ‹_›
  | zero_left | zero_right => simp
  | add_left => rw [add_mul]; exact U.add_mem ‹_› ‹_›
  | add_right => rw [mul_add]; exact U.add_mem ‹_› ‹_›
  | smul_left => rw [smul_mul_assoc]; exact U.smul_mem _ ‹_›
  | smul_right => rw [mul_smul_comm]; exact U.smul_mem _ ‹_›

theorem hoffman_mem_alg (w : List Bool) : hoffman w ∈ mzvAlgebra E :=
  Algebra.subset_adjoin (show hoffman w ∈
    {z | ∃ s, Admissible s ∧ (mzv s : ℂ) = z} from
    ⟨digits w, admissible_digits _, rfl⟩)

theorem mzv_mem_space (s : List ℕ) (hs : Admissible s) :
    (mzv s : ℂ) ∈ mzvSpace E s.sum :=
  Submodule.subset_span (by exact ⟨s,hs,rfl,rfl⟩)

structure HoffSpans (E : Type*) [Field E] [Algebra E ℂ] : Prop extends HoffMul E where
  space (n : ℕ) : mzvSpace E n = hoffSpan E n
  gen (i) : generators i ∈ hoffSpan E (generatorsWeight i)

theorem HoffSpans.algebra (hs : HoffSpans E) :
    (mzvAlgebra E).toSubmodule = Submodule.span E (Set.range hoffman) := by
  let B := Submodule.span E (Set.range hoffman)
  have sub (n : ℕ) : hoffSpan E n ≤ B :=
    Submodule.span_mono (Set.range_subset_iff.mpr (fun _ => Set.mem_range_self _))
  apply le_antisymm
  · intro z hz
    change z ∈ Algebra.adjoin E _ at hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨s,had,rfl⟩ := hz
      exact sub s.sum ((hs.space _).le (mzv_mem_space _ had))
    | algebraMap c =>
      simpa [Algebra.smul_def] using B.smul_mem c (sub 0 hs.one)
    | add _ _ _ _ h k => exact B.add_mem h k
    | mul _ _ _ _ h k =>
      apply prod_span_mem _ h k
      rintro _ ⟨w,rfl⟩ _ ⟨v,rfl⟩
      exact sub _ (hs.mul (mem_hoffSpan w) (mem_hoffSpan v))
  · refine Submodule.span_le.mpr (Set.range_subset_iff.mpr ?_)
    intro w
    exact hoffman_mem_alg w

theorem HoffSpans.basis (hs : HoffSpans E) (hai : AlgebraicIndependent E generators) :
    HoffmanBasisOver E := by
  have li := hoffman_independent hs.toHoffMul hs.gen hai generatorLy weight_generatorLy
    generatorLy_bijective.surjective
  refine ⟨li, hs.algebra, fun n => ?_⟩
  rw [hs.space]
  constructor
  · unfold hoffSpan
    congr 1
    ext z
    constructor
    · rintro ⟨⟨w,h⟩, rfl⟩
      exact ⟨w,h,rfl⟩
    rintro ⟨w,h,rfl⟩
    exact ⟨⟨w,h⟩,rfl⟩
  · let := Fintype.ofFinite (HWords n)
    have lin : LinearIndependent E (fun w : HWords n => hoffman w.1) :=
      li.comp _ Subtype.val_injective
    have dim : Module.finrank E (hoffSpan E n) = Fintype.card (HWords n) :=
      (linearIndependent_iff_card_eq_finrank_span.mp lin).symm
    rw [dim, ← Nat.card_eq_fintype_card]
    exact card_hwords n

theorem HoffSpans.free (hs : HoffSpans E) (hai : AlgebraicIndependent E generators) :
    FreeGeneratorsOver E := by
  have sp (n) := span_monomials hs.toHoffMul n hs.gen hai generatorLy weight_generatorLy
    (fun x _ => generatorLy_bijective.surjective x)
  refine ⟨hai, ?_, fun n => ?_⟩
  · apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨s,had,rfl⟩
      let B := Algebra.adjoin E (Set.range generators)
      have sub : mzvSpace E s.sum ≤ B.toSubmodule := by
        rw [hs.space, sp]
        refine Submodule.span_le.mpr (Set.range_subset_iff.mpr ?_)
        intro a
        exact B.prod_mem (fun i _ => B.pow_mem (Algebra.subset_adjoin (Set.mem_range_self _)) _)
      exact sub (mzv_mem_space s had)
    · refine Algebra.adjoin_le (Set.range_subset_iff.mpr ?_)
      intro i
      have sub : hoffSpan E (generatorsWeight i) ≤ (mzvAlgebra E).toSubmodule :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr (fun w => hoffman_mem_alg w.1))
      exact sub (hs.gen i)
  · rw [hs.space, sp]
    congr 1
    ext z
    constructor
    · rintro ⟨⟨a,h⟩,rfl⟩
      refine ⟨a, ?_, rfl⟩
      simpa [Finsupp.weight_apply, mul_comm] using h
    · rintro ⟨a,h,rfl⟩
      refine ⟨⟨a,?_⟩,rfl⟩
      simpa [Finsupp.weight_apply, mul_comm] using h

end hilbert

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
