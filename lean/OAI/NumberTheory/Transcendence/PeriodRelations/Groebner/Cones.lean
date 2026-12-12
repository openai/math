module

public import Mathlib.RingTheory.Polynomial.HilbertPoly

/-!
# Numerical cones and quantitative comparison

Purely numerical counting tools. We will use these to bound
Gröbner basis degrees both with fixed numbers of variables
and, for sparse elimination, beyond. Drawing
on classical methods (e.g., Dubé-style decompositions).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

/-- Monotone polynomial-growth majorants, for composing bounds. -/
structure Bound where
  toFun : ℕ → ℕ
  mono : Monotone toFun
  poly : ∃ N : ℕ, ∀ d, toFun d ≤ (d+2)^N

namespace Bound
instance : CoeFun Bound (fun _ => ℕ → ℕ) := ⟨toFun⟩

def arg : Bound := ⟨id, monotone_id, 1, by simp⟩

def const (n : ℕ) : Bound :=
  ⟨fun _ => n, monotone_const, n, fun _ =>
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left le_add_self _)⟩

instance (n : ℕ) : OfNat Bound n := ⟨const n⟩

private theorem add_pow_bound (x m n : ℕ) :
    (x+2)^m + (x+2)^n ≤ (x+2)^(max m n+1) := by
  rw [pow_succ]
  calc
    _ ≤ (x+2)^(max m n) + (x+2)^(max m n) :=
      Nat.add_le_add (Nat.pow_le_pow_right (by omega) (le_max_left ..))
        (Nat.pow_le_pow_right (by omega) (le_max_right ..))
    _ ≤ _ := by rw [Nat.mul_add, Nat.mul_two]; exact le_add_self

instance : Add Bound := ⟨fun p q =>
  ⟨fun x => p x + q x, fun _ _ h => Nat.add_le_add (p.mono h) (q.mono h), by
    obtain ⟨a, ha⟩ := p.poly
    obtain ⟨b, hb⟩ := q.poly
    exact ⟨_, fun x => (Nat.add_le_add (ha x) (hb x)).trans (add_pow_bound ..)⟩⟩⟩

instance : Mul Bound := ⟨fun p q =>
  ⟨fun x => p x * q x, fun _ _ h => Nat.mul_le_mul (p.mono h) (q.mono h), by
    obtain ⟨a, ha⟩ := p.poly
    obtain ⟨b, hb⟩ := q.poly
    exact ⟨a+b, fun x => by rw [pow_add]; exact Nat.mul_le_mul (ha x) (hb x)⟩⟩⟩

instance : Pow Bound ℕ := ⟨fun p n =>
  ⟨fun x => p x ^ n, fun _ _ h => Nat.pow_le_pow_left (p.mono h) _, by
    obtain ⟨a, ha⟩ := p.poly
    exact ⟨a*n, fun x => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha x) _⟩⟩⟩

def comp (p q : Bound) : Bound :=
  ⟨fun x => p (q x), fun _ _ h => p.mono (q.mono h), by
    obtain ⟨a, ha⟩ := p.poly
    obtain ⟨b, hb⟩ := (q+2).poly
    exact ⟨b*a, fun x => by rw [pow_mul]; exact (ha _).trans (Nat.pow_le_pow_left (hb x) _)⟩⟩

end Bound

namespace Cones

structure Cone where
  dim : ℕ
  root : ℕ

abbrev Bag := Multiset Cone

/-- Right shift with zero fill. -/
def delay (k : ℕ) : (ℕ → ℕ) →+ (ℕ → ℕ) where
  toFun f n := if k ≤ n then f (n-k) else 0
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; split <;> simp

theorem delay_apply (k : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    delay k f n = if k ≤ n then f (n-k) else 0 := rfl

@[simp] theorem delay_zero (f) : delay 0 f = f := by ext n; simp [delay_apply]

theorem delay_add (k l : ℕ) (f) : delay (k+l) f = delay k (delay l f) := by
  ext n
  simp only [delay_apply, Nat.sub_sub]
  split_ifs <;> first | rfl | omega

def slice (c : Cone) : ℕ → ℕ := delay c.root (Nat.multichoose c.dim)

def series : Bag →+ ℕ → ℕ where
  toFun s := (s.map slice).sum
  map_zero' := by simp
  map_add' := by simp

@[simp] theorem series_singleton (c) : series {c} = slice c := by simp [series]

@[simp] theorem series_cons (c s) : series (c ::ₘ s) = slice c + series s := by simp [series]

theorem step (d k : ℕ) :
    slice ⟨d+1, k⟩ = slice ⟨d, k⟩ + slice ⟨d+1, k+1⟩ := by
  simp only [slice, delay_add, ← map_add]
  congr 1
  ext n; cases n
  · simp [delay_apply]
  · simp [delay_apply, Nat.multichoose_succ_succ]

theorem slice_pos (d k n : ℕ) (h : k ≤ n) :
    slice ⟨d+1, k⟩ n = (n-k+d).choose d := by
  rw [slice, delay_apply, ite_eq_left h, Nat.multichoose_eq,
    show d+1+(n-k)-1=n-k+d by omega, Nat.choose_symm_add]

theorem cumulative_slice (d k n : ℕ) :
    ∑ i ∈ Finset.range (n+1), slice ⟨d, k⟩ i = slice ⟨d+1, k⟩ n := by
  induction n with
  | zero => simp [slice, delay_apply]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    conv => rhs; rw [step d k]
    rw [Pi.add_apply, Nat.add_comm]
    simp [slice, delay_apply]

open Polynomial

def cumulativePoly (s : Bag) : Polynomial ℚ :=
  (s.map fun c => preHilbertPoly ℚ c.dim c.root).sum

def count (n : ℕ) : Bag →+ ℕ where
  toFun s := s.countP (fun c => n ≤ c.dim)
  map_zero' := by simp
  map_add' := Multiset.countP_add _

def Dim (n : ℕ) (s : Bag) := ∀ c ∈ s, Cone.dim c ≤ n

def Roots (n : ℕ) (s : Bag) := ∀ c ∈ s, Cone.root c ≤ n

def Early (r : ℕ) (s : Bag) := ∀ c ∈ s, Cone.root c ≤ r + count c.dim s

variable {n r : ℕ} {s t : Bag}

@[simp] theorem dim_cons {c : Cone} :
    Dim n (c ::ₘ s) ↔ c.dim ≤ n ∧ Dim n s := by simp [Dim]
@[simp] theorem roots_cons {c : Cone} :
    Roots r (c ::ₘ s) ↔ c.root ≤ r ∧ Roots r s := by simp [Roots]
@[simp] theorem dim_add :
    Dim n (s+t) ↔ Dim n s ∧ Dim n t := by simp [Dim, or_imp, forall_and]
@[simp] theorem roots_add :
    Roots r (s+t) ↔ Roots r s ∧ Roots r t := by simp [Roots, or_imp, forall_and]

theorem count_cons (c) :
    count n (c ::ₘ s) = count n s + if n ≤ c.dim then 1 else 0 := Multiset.countP_cons ..

theorem count_le_card (n s) : count n s ≤ Multiset.card s :=
  Multiset.countP_le_card ..

theorem count_pos : 0 < count n s ↔ ∃ c ∈ s, n ≤ c.dim := Multiset.countP_pos

@[simp] theorem count_zero (s) : count 0 s = Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons => simp [count_cons, *]

theorem exists_roots (s : Bag) : ∃ n, Roots n s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp [Roots]⟩
  | @cons c s ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨_, roots_cons.mpr ⟨le_max_left _ n, fun d hd => (h d hd).trans (le_max_right ..)⟩⟩

theorem exists_max (hs : s ≠ 0) : ∃ c ∈ s, Dim c.dim s := by
  classical
  obtain ⟨c, hc, hmax⟩ := s.toFinset.exists_max_image Cone.dim (by simpa)
  simpa [Dim] using (show ∃ c ∈ s.toFinset, ∀ d ∈ s.toFinset, Cone.dim d ≤ c.dim from
    ⟨c, hc, hmax⟩)

theorem cumulativePoly_eval (h : Roots n s) :
    (cumulativePoly s).eval (n : ℚ) = (↑(∑ i ∈ Finset.range (n+1), series s i) : ℚ) := by
  induction s using Multiset.induction_on with
  | empty => simp [cumulativePoly]
  | @cons c s ih =>
    obtain ⟨dim, root⟩ := c
    obtain ⟨hr, h⟩ := roots_cons.mp h
    rw [series_cons]
    simp only [Pi.add_apply, Finset.sum_add_distrib, Nat.cast_add, cumulative_slice,
      slice_pos _ _ _ hr, ← ih h]
    change root ≤ n at hr
    simp [cumulativePoly, preHilbertPoly_eq_choose_add_sub ℚ dim (k := root) (n := n) (by omega),
      show n + dim - root = n - root + dim by omega]

theorem cumulativePoly_eq (eqn : series s = series t) :
    cumulativePoly s = cumulativePoly t := by
  obtain ⟨r, h⟩ := exists_roots (s+t)
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (f := fun i => (↑(r+i) : ℚ))
    (Nat.cast_injective.comp (add_right_injective r))).mono
  rintro _ ⟨i, rfl⟩
  obtain ⟨hs, ht⟩ := roots_add.mp (show Roots (r+i) (s+t) from
    fun c hc => (h c hc).trans le_self_add)
  simp only [Set.mem_ofPred_eq, cumulativePoly_eval hs, cumulativePoly_eval ht, eqn]

theorem cumulativePoly_degree (h : Dim n s) : (cumulativePoly s).natDegree ≤ n := by
  induction s using Multiset.induction_on with
  | empty => simp [cumulativePoly]
  | @cons c s ih =>
    obtain ⟨hc, h⟩ := dim_cons.mp h
    rw [cumulativePoly, Multiset.map_cons, Multiset.sum_cons]
    exact (natDegree_add_le ..).trans (max_le (by rwa [natDegree_preHilbertPoly]) (ih h))

theorem cumulativePoly_coeff (h : Dim n s) :
    n.factorial * (cumulativePoly s).coeff n = (count n s : ℚ) := by
  induction s using Multiset.induction_on with
  | empty => simp [cumulativePoly]
  | @cons c s ih =>
    obtain ⟨hc, h⟩ := dim_cons.mp h
    rw [cumulativePoly, Multiset.map_cons, Multiset.sum_cons, coeff_add, mul_add, count_cons]
    unfold cumulativePoly at ih
    rw [ih h]
    rcases hc.eq_or_lt with rfl|hc
    · rw [coeff_preHilbertPoly_self, mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero _)]
      simp [add_comm]
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_preHilbertPoly]), ite_eq_right hc.not_ge]
      simp

theorem dim_cumulativePoly : Dim (cumulativePoly s).natDegree s := by
  intro c hc
  obtain ⟨b, hb, h⟩ := exists_max (show s ≠ 0 by rintro rfl; simp at hc)
  refine (h c hc).trans (le_of_not_gt fun hn => ?_)
  have := cumulativePoly_coeff h
  rw [coeff_eq_zero_of_natDegree_lt hn, mul_zero] at this
  exact (count_pos.mpr ⟨_, hb, le_rfl⟩).ne' (by exact_mod_cast this.symm)

theorem Dim.mono (h : Dim n s) {k} (le : n ≤ k) : Dim k s :=
  fun _ hc => (h _ hc).trans le
theorem Roots.mono (h : Roots n s) {k} (le : n ≤ k) : Roots k s :=
  fun _ hc => (h _ hc).trans le
theorem Early.mono (h : Early n s) {k} (le : n ≤ k) : Early k s :=
  fun _ hc => (h _ hc).trans (Nat.add_le_add_right le _)

theorem Dim.transport (h : Dim n t) (eqn : series s = series t) : Dim n s :=
  dim_cumulativePoly.mono (by rw [cumulativePoly_eq eqn]; exact cumulativePoly_degree h)

theorem count_eq (eqn : series s = series t) (h : Dim n t) :
    count n s = count n t := by
  have := cumulativePoly_coeff (h.transport eqn)
  rw [cumulativePoly_eq eqn, cumulativePoly_coeff h] at this
  exact_mod_cast this.symm

theorem Early.add (h : Early r s) (h' : Early r t) : Early r (s+t) := by
  intro c hc; rw [map_add]
  rcases Multiset.mem_add.mp hc with hc|hc
  · exact (h _ hc).trans (Nat.add_le_add_left le_self_add _)
  · exact (h' _ hc).trans (Nat.add_le_add_left le_add_self _)

theorem Roots.early (h : Roots r s) : Early r s :=
  fun _ hc => (h _ hc).trans le_self_add

theorem Early.roots (h : Early r s) : Roots (r + s.card) s :=
  fun _ hc => (h _ hc).trans (Nat.add_le_add_left (count_le_card ..) _)

/-- Moving a cone later yields a small number of lower-dimensional cones. -/
theorem move (d k p : ℕ) :
    ∃ s : Bag, slice ⟨d+1, k⟩ = slice ⟨d+1, k+p⟩ + series s ∧
      Dim d s ∧ Roots (k+p) s ∧ s.card = p := by
  induction p with
  | zero => exact ⟨0, by simp [Dim, Roots]⟩
  | succ p ih =>
    obtain ⟨s, eqn, hd, hr, hc⟩ := ih
    refine ⟨⟨d, k+p⟩ ::ₘ s, ?_, dim_cons.mpr ⟨le_rfl, hd⟩,
      roots_cons.mpr ⟨Nat.le_succ _, hr.mono (Nat.le_succ _)⟩, by simp [hc]⟩
    rw [eqn, step d (k+p), series_cons, add_comm (slice ⟨d, k+p⟩), add_assoc]
    rfl

/-- Strip top-dimensional cones after moving to a common root. -/
theorem strip {r : ℕ} (hd : Dim (n+1) s)
    (hr : ∀ c ∈ s, Cone.dim c = n+1 → c.root ≤ r) :
    ∃ u v e : Bag, s = u + v ∧
      series s = count (n+1) s • slice ⟨n+1, r⟩ + series (u+e) ∧
      Dim n u ∧ v.card = count (n+1) s ∧
      Dim n e ∧ Roots r e ∧ e.card ≤ v.card * r := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, 0, 0, by simp [Dim, Roots]⟩
  | @cons c s ih =>

    obtain ⟨hc, hd⟩ := dim_cons.mp hd
    obtain ⟨u, v, e, h', eqn, hu, hv, he, her, hec⟩ := ih hd
      (fun c h => hr _ (Multiset.mem_cons.mpr (.inr h)))
    rcases lt_or_eq_of_le hc with lo|hi
    · refine ⟨c ::ₘ u, v, e, by rw [Multiset.cons_add, h'], ?_,
        dim_cons.mpr ⟨by omega, hu⟩, by simp [count_cons, hv, lo.not_ge], he, her, hec⟩
      rw [series_cons, eqn, count_cons, ite_eq_right lo.not_ge, Nat.add_zero (count (n+1) s),
        Multiset.cons_add, series_cons, add_left_comm]
    · have hcr := hr c (by simp) hi
      obtain ⟨f, hf, hfd, hfr, hfc⟩ := move n c.root (r-c.root)
      rw [Nat.add_sub_of_le hcr] at hf hfr
      refine ⟨u, c ::ₘ v, f+e, by rw [Multiset.add_cons, h'], ?_, hu,
        by simp [count_cons, hv, hi], dim_add.mpr ⟨hfd, he⟩, roots_add.mpr ⟨hfr, her⟩, ?_⟩
      · have heq : (⟨n+1, c.root⟩ : Cone) = c := by rw [← hi]
        rw [heq] at hf
        rw [series_cons, hf, eqn, count_cons, ite_eq_left (le_of_eq hi.symm), add_smul, one_smul]
        simp only [map_add]
        ac_rfl
      · rw [Multiset.card_add, Multiset.card_cons, Nat.add_mul, Nat.one_mul, hfc]
        omega

open OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Bound (arg)

def cost : ℕ → Bound
  | 0 => arg
  | n+1 => (cost n).comp (arg+arg + arg*(arg+arg)) + arg

/-- Numerical cone comparison. Control on late roots for s, plus small
`t` with matching series, bounds the number of cones in `s`. -/
theorem card_bound (he : Early r s)
    (eqn : series s = series t)
    (hd : Dim n t) (hr : Roots r t) (hc : t.card ≤ r) :
    s.card ≤ cost n r := by
  induction n generalizing s t r with
  | zero =>
    rw [← count_zero s, count_eq eqn hd, count_zero, cost]
    exact hc
  | succ n ih =>
    let k := r+r
    have eqc := count_eq eqn hd
    have cnt := (count_le_card (n+1) t).trans hc
    obtain ⟨u, v, e, hs, es, hud, hvc, hed, her, -⟩ := strip (r := k) (hd.transport eqn)
      (fun c hc hdim => (he _ hc).trans
        (Nat.add_le_add_left (by rwa [hdim, eqc]) r))
    obtain ⟨u', v', e', ht, et, hud', hvc', hed', her', hec'⟩ := strip (r := k) hd
      (fun c hc _ => (hr _ hc).trans le_self_add)
    rw [es, et, eqc] at eqn
    have heu : Early k u := by
      intro c hc
      have hh := he c (by simp [hs, hc])
      have hcv := count_le_card c.dim v
      rw [hs, map_add] at hh
      unfold k; omega

    have hur' : Roots k u' := by
      rw [ht, roots_add] at hr
      exact hr.1.mono le_self_add
    have huc' : (u'+e').card ≤ k+r*k := by
      rw [ht, Multiset.card_add] at hc
      rw [Multiset.card_add]
      exact Nat.add_le_add ((le_self_add.trans hc).trans le_self_add)
        (hec'.trans (Nat.mul_le_mul_right _ (hvc'.le.trans cnt)))
    have recb := ih ((heu.add her.early).mono le_self_add)
      (add_left_cancel eqn) (dim_add.mpr ⟨hud', hed'⟩)
      ((roots_add.mpr ⟨hur', her'⟩).mono le_self_add) huc'
    rw [hs, Multiset.card_add, cost]
    rw [Multiset.card_add] at recb
    exact Nat.add_le_add (le_self_add.trans recb) (hvc.le.trans (eqc.le.trans cnt))

def shift (k : ℕ) : Bag →+ Bag where
  toFun s := s.map fun c => ⟨c.dim, k+c.root⟩
  map_zero' := by simp
  map_add' := by simp

theorem mem_shift {c : Cone} {k} :
    c ∈ shift k s ↔ ∃ b ∈ s, (⟨b.dim, k+b.root⟩ : Cone) = c :=
  Multiset.mem_map

theorem dim_shift {k} : Dim n (shift k s) ↔ Dim n s := by simp [Dim, mem_shift]

theorem count_shift (k n s) :
    count n (shift k s) = count n s := by
  simp [count, shift, Multiset.countP_map]
  rw [Multiset.countP_eq_card_filter]

theorem card_shift (k s) : (shift k s).card = s.card := by simp [shift]

theorem Early.shift (k) (h : Early r s) : Early (k+r) (shift k s) := by
  intro c hc
  obtain ⟨b, hb, rfl⟩ := mem_shift.mp hc
  simpa [count_shift, add_assoc] using h _ hb

theorem Roots.shift (k) (h : Roots r s) : Roots (k+r) (shift k s) := by
  intro c hc
  obtain ⟨b, hb, rfl⟩ := mem_shift.mp hc
  simpa using h _ hb

theorem series_shift (k s) : series (shift k s) = delay k (series s) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons c s ih =>
    have : shift k (c ::ₘ s) = ⟨c.dim, k+c.root⟩ ::ₘ shift k s := by simp [shift]
    simp [this, slice, delay_add, ih]

def Valid (r : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ s : Bag, series s = f ∧ Early r s

def Tiny (n r : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ s : Bag, series s = f ∧ Dim n s ∧ Roots r s ∧ s.card ≤ r

def Envelope (n r : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ g, Valid r g ∧ Tiny n r (f+g)

variable {k n' r' : ℕ} {f g : ℕ → ℕ}

theorem Valid.zero : Valid r 0 := ⟨0, by simp, by simp [Early]⟩

theorem Valid.add (h : Valid r f) (h' : Valid r g) : Valid r (f + g) := by
  obtain ⟨s, rfl, hs⟩ := h
  obtain ⟨t, rfl, ht⟩ := h'
  exact ⟨_, map_add .., hs.add ht⟩

theorem Valid.delay (k) (h : Valid r f) : Valid (k+r) (delay k f) := by
  obtain ⟨s, rfl, hs⟩ := h
  exact ⟨_, series_shift .., hs.shift k⟩

theorem Valid.mono (h : Valid r f) (le : r ≤ r') : Valid r' f := by
  obtain ⟨s, rfl, hs⟩ := h
  exact ⟨_, rfl, hs.mono le⟩

theorem Tiny.zero : Tiny n r 0 := ⟨0, by simp [Dim, Roots]⟩

theorem Tiny.mono (h : Tiny n r f) (le : n ≤ n') (le' : r ≤ r') : Tiny n' r' f := by
  obtain ⟨s, rfl, hd, hr, hc⟩ := h
  exact ⟨_, rfl, hd.mono le, hr.mono le', hc.trans le'⟩

theorem Tiny.add (h : Tiny n r f) (h' : Tiny n r' g) :
    Tiny n (r+r') (f+g) := by
  obtain ⟨s, rfl, hd, hr, hc⟩ := h
  obtain ⟨t, rfl, hd', hr', hc'⟩ := h'
  exact ⟨_, map_add .., dim_add.mpr ⟨hd, hd'⟩,
    roots_add.mpr ⟨hr.mono le_self_add, hr'.mono le_add_self⟩,
    by rw [Multiset.card_add]; exact Nat.add_le_add hc hc'⟩

theorem Tiny.delay (k) (h : Tiny n r f) : Tiny n (k+r) (delay k f) := by
  obtain ⟨s, rfl, hd, hr, hc⟩ := h
  exact ⟨_, series_shift .., dim_shift.mpr hd, hr.shift _, by rw [card_shift]; omega⟩

theorem Tiny.multichoose (n) : Tiny n 1 (Nat.multichoose n) :=
  ⟨{⟨n, 0⟩}, by simp [Dim, Roots, slice]⟩

theorem Tiny.envelope (h : Tiny n r f) : Envelope n r f :=
  ⟨_, Valid.zero, by rwa [add_zero]⟩

theorem Envelope.mono (h : Envelope n r f) (le : n ≤ n') (le' : r ≤ r') :
    Envelope n' r' f := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨_, hg.mono le', h.mono le le'⟩

theorem Envelope.add (h : Envelope n r f) (h' : Envelope n r' g) :
    Envelope n (r+r') (f+g) := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, h'⟩ := h'
  exact ⟨_, (ha.mono le_self_add).add (hb.mono le_add_self), by
    rw [add_add_add_comm]; exact h.add h'⟩

theorem Envelope.delay (k) (h : Envelope n r f) :
    Envelope n (k+r) (delay k f) := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨_, hg.delay k, by rw [← map_add]; exact h.delay k⟩

theorem Envelope.of_add (h : Envelope n r (f+g)) (v : Valid r g) :
    Envelope n r f := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨_, v.add ha, by rwa [← add_assoc]⟩

theorem envelope_control (h : Envelope n r (series s)) (he : Early r s) :
    Dim n s ∧ s.card ≤ cost n r := by
  obtain ⟨f, ⟨u, rfl, heu⟩, t, eq, hd, hr, hc⟩ := h
  rw [← map_add] at eq
  have := card_bound (he.add heu) eq.symm hd hr hc
  rw [Multiset.card_add] at this
  exact ⟨(dim_add.mp (hd.transport eq.symm)).1, by omega⟩

theorem Envelope.unshift (h : Envelope n r (Cones.delay k f)) (v : Valid 0 f)
    (hk : k ≤ r) : Tiny n (cost n r) f := by
  obtain ⟨s, rfl, he⟩ := v
  rw [← series_shift] at h
  obtain ⟨hd, hc⟩ := envelope_control h ((he.shift k).mono (by simpa))
  rw [card_shift] at hc
  exact ⟨_, rfl, dim_shift.mp hd, he.roots.mono (by simpa), hc⟩

theorem Tiny.delta (b : ℕ) :
    Tiny n b (fun i => if i = 0 then b else 0) := by
  induction b with
  | zero => convert Tiny.zero using 1; ext; simp
  | succ b ih =>
    have t := ih.add ((Tiny.multichoose 0).mono (Nat.zero_le _) le_rfl)
    convert t using 1
    ext i; cases i <;> simp

theorem Tiny.finite {b : ℕ} (h : ∀ i, f i ≤ b) (h' : ∀ i, k ≤ i → f i = 0) :
    Tiny n (k*(b+1)) f := by
  induction k generalizing f with
  | zero =>
    have : f = 0 := funext (fun i => h' _ (by omega))
    exact this ▸ Tiny.zero
  | succ k ih =>
    have t := ih (f := fun i => f (i+1)) (fun _ => h _) (fun _ hi => h' _ (by omega))
    have p := ((Tiny.delta (f 0)).add (t.delay 1)).mono le_rfl
      (r' := (k+1)*(b+1)) (by rw [Nat.succ_mul]; have := h 0; omega)
    convert p using 1; ext i; cases i <;> simp [delay_apply]

theorem Tiny.postulation (h : Tiny n r f) :
    ∃ p : Polynomial ℚ, p.natDegree ≤ n ∧ ∀ i, r < i → p.eval (i : ℚ) = (f i : ℚ) := by
  obtain ⟨s, rfl, hd, hr, -⟩ := h
  refine ⟨cumulativePoly s - (cumulativePoly s).comp (X - C 1), ?_, ?_⟩
  · have h₂ : ((cumulativePoly s).comp (X - C 1)).natDegree ≤ n := by
      rw [natDegree_comp, natDegree_X_sub_C 1, mul_one]
      exact cumulativePoly_degree hd
    simpa only [max_self] using natDegree_sub_le_of_le (cumulativePoly_degree hd) h₂
  · rintro (_|i) hi
    · omega
    have he : (X - C 1 : Polynomial ℚ).eval (↑(i+1) : ℚ) = (i : ℚ) := by simp
    rw [eval_sub, eval_comp, he, cumulativePoly_eval (hr.mono hi.le),
      cumulativePoly_eval (hr.mono (show r ≤ i by omega)), Finset.sum_range_succ]
    simp

end Cones
end OAI.NumberTheory.Transcendence.PeriodRelations.Groebner
