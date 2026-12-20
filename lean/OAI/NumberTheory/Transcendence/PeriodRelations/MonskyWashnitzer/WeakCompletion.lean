module

public import OAI.NumberTheory.Transcendence.Shared.ModPower


@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Degree bound: representable by an S-polynomial of degree ≤ n
in the elements of s. -/
inductive Deg (S : Subring A) (s : Set A) : ℕ → A → Prop where
  | const {n} {a} (ha : a ∈ S) : Deg S s n a
  | step {n} {x y} (hx : x ∈ s) (hy : Deg S s n y) : Deg S s (n+1) (x*y)
  | add {n} {x y} (hx : Deg S s n x) (hy : Deg S s n y) : Deg S s n (x+y)

variable {S : Subring A} {s : Set A} {T : Subring B} {t : Set B}

namespace Deg

variable {m n k : ℕ} {x y : A}

lemma zero : Deg S s n 0 := .const (zero_mem S)
lemma one : Deg S s n 1 := .const (one_mem S)
lemma natCast (p : ℕ) : Deg S s n (p : A) := .const (natCast_mem S p)
lemma intCast (p : ℤ) : Deg S s n (p : A) := .const (intCast_mem S p)
lemma var (hx : x ∈ s) : Deg S s 1 x := by
  simpa only [mul_one] using step hx (one (n := 0) (S := S))

lemma mono (h : Deg S s m x) (hle : m ≤ n) : Deg S s n x := by
  induction h generalizing n with
  | const ha => exact .const ha
  | step hx _ ih =>
    cases n with
    | zero => omega
    | succ n => exact .step hx (ih (by omega))
  | add _ _ ih jh => exact .add (ih hle) (jh hle)

lemma const_mul (h : Deg S s m x) (hy : y ∈ S) : Deg S s m (y * x) := by
  induction h with
  | const ha => exact .const (mul_mem hy ha)
  | step hx _ ih => rw [mul_left_comm]; exact .step hx ih
  | add _ _ ih jh => rw [mul_add]; exact .add ih jh

lemma mul_const (h : Deg S s m x) (hy : y ∈ S) : Deg S s m (x * y) := by
  rw [mul_comm]; exact const_mul h hy

lemma neg (h : Deg S s m x) : Deg S s m (-x) := by
  simpa only [neg_one_mul] using const_mul h (neg_mem (one_mem S))

lemma sub (h : Deg S s m x) (h' : Deg S s m y) : Deg S s m (x-y) := by
  rw [sub_eq_add_neg]
  exact .add h h'.neg

lemma sum {ι : Type*} {u : Finset ι} {f : ι → A} (h : ∀ i ∈ u, Deg S s m (f i)) :
    Deg S s m (∑ i ∈ u, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma mul (h : Deg S s m x) (h' : Deg S s n y) : Deg S s (m+n) (x*y) := by
  induction h with
  | const hx => exact (h'.const_mul hx).mono (Nat.le_add_left _ _)
  | step hx _ ih => rw [mul_assoc, Nat.add_right_comm]; exact .step hx ih
  | add _ _ ih jh => rw [add_mul]; exact .add ih jh

lemma pow (h : Deg S s m x) (n : ℕ) : Deg S s (m*n) (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul h

lemma mem_of_zero (h : Deg S s 0 x) : x ∈ S := by
  generalize he : 0 = d at h
  induction h with
  | const hx => exact hx
  | step => omega
  | add _ _ ih jh => exact add_mem (ih he) (jh he)

lemma map (h : Deg S s m x) (f : A →+* B) (hS : S ≤ T.comap f) (hs : Set.MapsTo f s t) :
    Deg T t m (f x) := by
  induction h with
  | const hx => exact .const (hS hx)
  | step hx _ ih => rw [map_mul]; exact .step (hs hx) ih
  | add _ _ ih jh => rw [map_add]; exact .add ih jh

lemma subset (h : Deg S s m x) {u : Set A} (e : s ⊆ u) : Deg S u m x :=
  h.map (RingHom.id _) (fun _ hx => hx) (fun _ hx => e hx)

lemma enlarge (h : Deg S s m x) {U : Subring A} (e : S ≤ U) : Deg U s m x :=
  h.map (RingHom.id _) (fun _ hx => e hx) (fun _ hx => hx)

/-- Slow substitution; allows coefficients to have positive degree too. -/
lemma subst' (h : Deg S s m x) (f : A →+* B) {d : ℕ}
    (hS : ∀ y ∈ S, Deg T t d (f y)) (hs : ∀ y ∈ s, Deg T t k (f y)) :
    Deg T t (d + k*m) (f x) := by
  induction h with
  | const hx => exact (hS _ hx).mono (Nat.le_add_right ..)
  | step hx _ ih =>
    rw [map_mul, Nat.mul_succ, ← Nat.add_assoc, Nat.add_comm _ k]
    exact (hs _ hx).mul ih
  | add _ _ ih jh => rw [map_add]; exact .add ih jh

lemma subst (h : Deg S s m x) {u : Set A} (e : ∀ y ∈ s, Deg S u k y) :
    Deg S u (k*m) x :=
  (h.subst' (RingHom.id _) (d := 0) (fun _ hz => .const hz) e).mono
    (by rw [Nat.zero_add])

lemma lift (h : Deg S s m x) (f : B →+* A) (hS : S ≤ T.map f) (hs : s ⊆ f '' t) :
    ∃ y, Deg T t m y ∧ f y = x := by
  induction h with
  | const hx => obtain ⟨y, hy, e⟩ := hS hx; exact ⟨y, .const hy, e⟩
  | step hx _ ih =>
    obtain ⟨z,hz,rfl⟩ := hs hx
    obtain ⟨y,hy,rfl⟩ := ih
    exact ⟨_, .step hz hy, map_mul _ _ _⟩
  | add _ _ ih jh =>
    obtain ⟨x,hx,rfl⟩ := ih
    obtain ⟨y,hy,rfl⟩ := jh
    exact ⟨_, .add hx hy, map_add _ _ _⟩

open scoped Pointwise

lemma induction_prod (h : Deg S s m x) {P : A → Prop}
    (term : ∀ a ∈ ((insert 1 s)^m), ∀ c ∈ S, P (a*c))
    (sum : ∀ u v, P u → P v → P (u+v)) : P x := by
  induction h generalizing P with
  | const hx =>
    simpa only [one_mul] using term _ (Set.one_mem_pow (Set.mem_insert _ _)) _ hx
  | @step n z y hz _ ih =>
    refine ih (P := fun a => P (z*a)) ?_
      (fun u v hu hv => by rw [mul_add]; exact sum _ _ hu hv)
    intro a ha c hc
    rw [← mul_assoc]
    refine term _ ?_ _ hc
    rw [pow_succ']
    exact Set.mul_mem_mul (Set.mem_insert_of_mem _ hz) ha
  | add _ _ ih jh => exact sum _ _ (ih term sum) (jh term sum)

lemma of_mem_pow (hx : x ∈ ((insert 1 s)^m)) : Deg S s m x := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero] at hx
    have : x = 1 := hx
    rw [this]; exact .one
  | succ m ih =>
    rw [pow_succ', Set.mem_mul] at hx
    obtain ⟨u,hu,x,hx,rfl⟩ := hx
    rcases hu with rfl|hu
    · rw [one_mul]; exact (ih hx).mono (Nat.le_succ _)
    · exact .step hu (ih hx)

lemma block (h : Deg S s (k*m) x) : Deg S ((insert 1 s)^k) m x := by
  apply h.induction_prod (sum := fun _ _ => add)
  intro a ha c hc
  apply mul_const _ hc
  apply of_mem_pow
  rw [Set.insert_eq_of_mem (Set.one_mem_pow (Set.mem_insert _ _)), ← pow_mul]
  exact ha

lemma finite_block (hs : s.Finite) (k : ℕ) : ((insert 1 s)^k).Finite := by
  induction k with
  | zero => rw [pow_zero]; exact Set.finite_singleton _
  | succ k ih => rw [pow_succ]; exact ih.mul (hs.insert _)

end Deg

/-- Linear degree growth. -/
def Growth (S : Subring A) (x : ℕ → A) : Prop :=
  ∃ s : Set A, s.Finite ∧ ∀ n, Deg S s (n+1) (x n)

namespace Growth

variable {x y : ℕ → A}

lemma of_deg (hs : s.Finite) (k : ℕ) (h : ∀ n, Deg S s (k*(n+1)) (x n)) :
    Growth S x :=
  ⟨_, Deg.finite_block hs k, fun n => (h n).block⟩

lemma of_var (hs : s.Finite) (h : ∀ n, x n ∈ s) : Growth S x :=
  ⟨s, hs, fun n => (Deg.var (h n)).mono (Nat.succ_pos n)⟩

lemma of_mem (h : ∀ n, x n ∈ S) : Growth S x :=
  ⟨_, Set.finite_empty, fun n => .const (h n)⟩

lemma top (x : ℕ → A) : Growth ⊤ x :=
  of_mem fun _ => trivial

lemma const (S : Subring A) (a : A) : Growth S (fun _ => a) :=
  of_var (Set.finite_singleton a) fun _ => rfl

lemma pair (hx : Growth S x) (hy : Growth S y) :
    ∃ s : Set A, s.Finite ∧
      (∀ n, Deg S s (n+1) (x n)) ∧ ∀ n, Deg S s (n+1) (y n) := by
  obtain ⟨s,hs,hx⟩ := hx
  obtain ⟨u,hu,hy⟩ := hy
  exact ⟨_,hs.union hu, fun n => (hx n).subset Set.subset_union_left,
    fun n => (hy n).subset Set.subset_union_right⟩

lemma add (hx : Growth S x) (hy : Growth S y) : Growth S (fun n => x n + y n) := by
  obtain ⟨s,hs,hx,hy⟩ := hx.pair hy
  exact ⟨s,hs,fun n => .add (hx n) (hy n)⟩

lemma neg (hx : Growth S x) : Growth S (fun n => -x n) := by
  obtain ⟨s,hs,hx⟩ := hx
  exact ⟨s,hs,fun n => (hx n).neg⟩

lemma sub (hx : Growth S x) (hy : Growth S y) : Growth S (fun n => x n - y n) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma mul (hx : Growth S x) (hy : Growth S y) : Growth S (fun n => x n * y n) := by
  obtain ⟨s,hs,hx,hy⟩ := hx.pair hy
  exact of_deg hs 2 fun n => ((hx n).mul (hy n)).mono (by omega)

lemma geom (S : Subring A) (a : A) : Growth S (fun n => a^n) :=
  ⟨_, Set.finite_singleton a, fun n =>
    ((Deg.var (Set.mem_singleton a)).pow n).mono (by omega)⟩

lemma shift (hx : Growth S x) (k : ℕ) : Growth S (fun n => x (k+n)) := by
  obtain ⟨s,hs,hx⟩ := hx
  refine of_deg hs (k+1) fun n => (hx _).mono ?_
  rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega

lemma map (hx : Growth S x) (f : A →+* B) (h : S ≤ T.comap f) : Growth T (fun n => f (x n)) := by
  obtain ⟨s,hs,hx⟩ := hx
  exact ⟨_, hs.image f, fun n => (hx n).map f h (fun _ ha => ⟨_,ha,rfl⟩)⟩

lemma lift (hx : Growth S x) (f : B →+* A) (h : S ≤ T.map f)
    (hf : Function.Surjective f) : ∃ y, Growth T y ∧ ∀ n, f (y n) = x n := by
  obtain ⟨s,hs,hx⟩ := hx
  choose g hg using hf
  have e : s ⊆ f '' (g '' s) := fun a ha => ⟨_,⟨_,ha,rfl⟩,hg a⟩
  choose y hy hfy using fun n => (hx n).lift f h e
  exact ⟨y, ⟨_,hs.image g,hy⟩, hfy⟩

end Growth

/-! ### Summing digits

We write `Digits.cut p x n` for the sum up to precision n
and `Digits.read p x n` for its value modulo p^n.
-/

namespace Digits

variable (p : ℕ)

def cut (x : ℕ → A) (n : ℕ) : A :=
  ∑ i ∈ Finset.range n, (p:A)^i * x i

@[simp] lemma cut_zero (x : ℕ → A) : cut p x 0 = 0 := by simp [cut]
lemma cut_succ (x : ℕ → A) (n : ℕ) :
    cut p x (n+1) = cut p x n + (p:A)^n * x n :=
  Finset.sum_range_succ _ _

lemma cut_add (x : ℕ → A) (m n : ℕ) :
    cut p x (m+n) = cut p x m + (p:A)^m * cut p (fun i => x (m+i)) n := by
  simp only [cut, Finset.sum_range_add, pow_add, mul_assoc, Finset.mul_sum]

lemma map_pmul {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (f : F) (a : A) (n : ℕ) : f ((p:A)^n * a) = (p:B)^n * f a := by
  simpa only [nsmul_eq_mul, Nat.cast_pow] using map_nsmul f (p^n) a

lemma map_cut {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (f : F) (x : ℕ → A) (n : ℕ) :
    f (cut p x n) = cut p (fun i => f (x i)) n := by
  simp only [cut, map_sum, map_pmul]

lemma cut_deg (x : ℕ → A) (hx : ∀ i, Deg S s (i+1) (x i)) (n : ℕ) :
    Deg S s n (cut p x n) :=
  .sum fun i hi =>
    ((hx i).mono (Finset.mem_range.mp hi)).const_mul (pow_mem (natCast_mem S _) _)

def read (x : ℕ → A) (n : ℕ) : ModPower p A n := ModPower.mk p n (cut p x n)

lemma mk_cut (x : ℕ → A) {m n : ℕ} (h : m ≤ n) :
    ModPower.mk p m (cut p x n) = read p x m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [cut_add, map_add, map_pmul, ModPower.pow_eq_zero, zero_mul, add_zero]; rfl

lemma compatible_read (x : ℕ → A) : ModPower.Compatible (read p x) :=
  fun _ _ h => mk_cut p x h

lemma read_split (x : ℕ → A) (k n : ℕ) :
    read p x n = ModPower.mk p n (cut p x k) + (p : ModPower p A n)^k *
      read p (fun i => x (k+i)) n := by
  rw [← mk_cut p x (Nat.le_add_left n k), cut_add, map_add, map_pmul]; rfl

lemma read_add (x y : ℕ → A) (n : ℕ) :
    read p (fun i => x i + y i) n = read p x n + read p y n := by
  simp only [read, cut, mul_add, Finset.sum_add_distrib, map_add]

lemma read_neg (x : ℕ → A) (n : ℕ) :
    read p (fun i => -x i) n = -read p x n := by
  simp only [read, cut, mul_neg, Finset.sum_neg_distrib, map_neg]

lemma read_map (x : ℕ → A) (f : A →+* B) (n : ℕ) :
    read p (fun i => f (x i)) n = ModPower.map p n f (read p x n) := by
  rw [read, read, ← map_cut]; rfl

lemma mk_apply {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (f : F) {a b : A} {n : ℕ} (h : ModPower.mk p n a = ModPower.mk p n b) :
    ModPower.mk p n (f a) = ModPower.mk p n (f b) := by
  obtain ⟨c,hc⟩ := (ModPower.mk_eq_mk p).mp h
  rw [ModPower.mk_eq_mk, ← map_sub, hc, map_pmul]; exact dvd_mul_right ..

/-- A pure digit in slot 0. -/
def pure (a : A) : ℕ → A := fun i => if i = 0 then a else 0

lemma pure_deg {a : A} {k : ℕ} (ha : Deg S s k a) (i : ℕ) : Deg S s (k+i) (pure a i) := by
  unfold pure
  split
  · exact ha.mono (Nat.le_add_right ..)
  · exact .zero

lemma pure_growth (S : Subring A) (a : A) : Growth S (pure a) :=
  ⟨_, Set.finite_singleton a, fun i =>
    (pure_deg (Deg.var (Set.mem_singleton a)) i).mono (by omega)⟩

lemma read_pure (a : A) (n : ℕ) :
    read p (pure a) n = ModPower.mk p n a := by
  rw [← mk_cut p _ (Nat.le_succ n)]
  congr 1
  rw [cut, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos n))]
  · simp [pure]
  · intro i _ h; rw [pure, ite_eq_right h, mul_zero]

open Finset in
private lemma sum_diagonal (n : ℕ) (f : ℕ × ℕ → A)
    (hv : ∀ i j, n ≤ i+j → f (i,j) = 0) :
    ∑ k ∈ range n, ∑ a ∈ antidiagonal k, f a =
      ∑ i ∈ range n, ∑ j ∈ range n, f (i,j) := by
  have e (a : ℕ × ℕ) : a ∈ (range n).biUnion antidiagonal ↔ a.1+a.2 < n := by simp
  rw [← sum_product', ← sum_biUnion]
  · apply sum_subset
    · intro a ha
      rw [e] at ha
      rw [mem_product, mem_range, mem_range]
      omega
    · rintro ⟨i,j⟩ _ h
      exact hv _ _ (le_of_not_gt (mt (e (i,j)).mpr h))
  · intro i _ j _ ne
    exact disjoint_left.mpr fun _ ha hb =>
      ne ((mem_antidiagonal.mp ha).symm.trans (mem_antidiagonal.mp hb))

/-- Diagonal flattening. -/
def diagonal (x : ℕ → ℕ → A) (k : ℕ) : A :=
  ∑ ij ∈ Finset.antidiagonal k, x ij.1 ij.2

lemma diagonal_deg {d : ℕ} {x : ℕ → ℕ → A}
    (h : ∀ i j, Deg S s (d + i + j) (x i j)) (k : ℕ) :
    Deg S s (d+k) (diagonal x k) := by
  apply Deg.sum
  intro ij hij
  rw [← Finset.mem_antidiagonal.mp hij, ← Nat.add_assoc]
  exact h _ _

lemma read_diagonal (x : ℕ → ℕ → A) (n : ℕ) :
    read p (diagonal x) n = cut p (fun i => read p (x i) n) n := by
  simp only [read, map_cut]
  simp only [cut, Finset.mul_sum]
  let f (a : ℕ × ℕ) :=
    (p : ModPower p A n)^a.1 * ((p : ModPower p A n)^a.2 * ModPower.mk p n (x a.1 a.2))
  refine Eq.trans ?_ (sum_diagonal n f ?_)
  · apply Finset.sum_congr rfl
    intro k _
    rw [diagonal, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [← Finset.mem_antidiagonal.mp hij, pow_add, mul_assoc]
  · intro i j h
    dsimp only [f]
    rw [← mul_assoc, ← pow_add, pow_eq_zero_of_le h (ModPower.pow_eq_zero ..), zero_mul]

def conv (x y : ℕ → A) : ℕ → A := diagonal fun i j => x i * y j

lemma conv_deg {x y : ℕ → A} {d e : ℕ} (hx : ∀ i, Deg S s (d+i) (x i))
    (hy : ∀ j, Deg S s (e+j) (y j)) (k : ℕ) :
    Deg S s (d+e+k) (conv x y k) :=
  diagonal_deg (fun i j => ((hx i).mul (hy j)).mono (by omega)) k

lemma conv_growth {x y : ℕ → A} (hx : Growth S x) (hy : Growth S y) :
    Growth S (conv x y) := by
  obtain ⟨s,hs,hx,hy⟩ := hx.pair hy
  simp_rw [Nat.add_comm _ 1] at hx hy
  exact Growth.of_deg hs 2 fun i => (conv_deg hx hy i).mono (by omega)

lemma cut_mul (x : ℕ → A) (a : A) (n : ℕ) :
    cut p x n * a = cut p (fun i => x i * a) n := by
  simp only [cut, Finset.sum_mul, mul_assoc]

lemma mul_cut (a : A) (x : ℕ → A) (n : ℕ) :
    a * cut p x n = cut p (fun i => a * x i) n := by
  rw [mul_comm, cut_mul]; simp only [mul_comm a]

lemma read_conv (x y : ℕ → A) (n : ℕ) :
    read p (conv x y) n = read p x n * read p y n := by
  rw [conv, read_diagonal]
  simp only [read, map_cut, map_mul, cut_mul]
  simp only [mul_cut]

end Digits

/-- x sums p-adically to a. -/
def HasDigits (p : ℕ) (x : ℕ → A) (a : A) : Prop :=
  ∀ n, ModPower.mk p n a = Digits.read p x n

namespace HasDigits

variable {p : ℕ} {x y : ℕ → A} {a b : A}

lemma unique [IsHausdorff (powerIdeal p A) A] (ha : HasDigits p x a) (hb : HasDigits p x b) :
    a = b :=
  ModPower.ext p fun n => (ha n).trans (hb n).symm

lemma map (h : HasDigits p x a) {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (f : F) : HasDigits p (fun i => f (x i)) (f a) := by
  intro n
  rw [Digits.read, ← Digits.map_cut]
  exact Digits.mk_apply _ f (h n)

lemma pure (p : ℕ) (a : A) : HasDigits p (Digits.pure a) a :=
  fun n => (Digits.read_pure p a n).symm

lemma add (ha : HasDigits p x a) (hb : HasDigits p y b) :
    HasDigits p (fun i => x i + y i) (a+b) := by
  intro n; rw [map_add, ha, hb, Digits.read_add]

lemma neg (ha : HasDigits p x a) : HasDigits p (fun i => -x i) (-a) := by
  intro n; rw [map_neg, ha, Digits.read_neg]

lemma mul (ha : HasDigits p x a) (hb : HasDigits p y b) :
    HasDigits p (Digits.conv x y) (a*b) := by
  intro n; rw [map_mul, ha, hb, Digits.read_conv]

lemma diagonal {w : ℕ → ℕ → A} (ha : HasDigits p x a) (hw : ∀ i, HasDigits p (w i) (x i)) :
    HasDigits p (Digits.diagonal w) a := by
  intro n
  rw [ha, Digits.read_diagonal, Digits.read, Digits.map_cut]
  rw [show (fun i => ModPower.mk p n (x i)) = _ from funext fun i => hw i n]

lemma of_shift (k : ℕ) (h : HasDigits p (fun i => x (k+i)) a) :
    HasDigits p x (Digits.cut p x k + (p:A)^k * a) := by
  intro n
  rw [map_add, Digits.map_pmul, h, Digits.read_split p x k]

end HasDigits

lemma Digits.exists_read {p : ℕ} {f : ∀ n, ModPower p A n} (hf : ModPower.Compatible f) :
    ∃ x : ℕ → A, ∀ n, f n = Digits.read p x n := by
  let a : ℕ → A
    | 0 => 0
    | n+1 => (ModPower.mk_surjective p _ (f (n+1))).choose
  have ha : ∀ n, ModPower.mk p n (a n) = f n
    | 0 => (ModPower.subsingleton_zero ..).elim ..
    | _+1 => (ModPower.mk_surjective p _ _).choose_spec
  have hd (n : ℕ) : (p:A)^n ∣ a (n+1) - a n := by
    rw [← ModPower.mk_eq_mk, ha, ← ModPower.down_mk p (Nat.le_succ n), ha, hf]
  choose x hx using hd
  refine ⟨x, fun n => (ha n).symm.trans (congrArg _ ?_)⟩
  induction n with
  | zero => exact (Digits.cut_zero ..).symm
  | succ n ih => rw [Digits.cut_succ, ← hx, ← ih, add_sub_cancel]

/-- The usual weak completeness condition relative to the coefficients S. -/
structure WeaklyComplete (p : ℕ) (S : Subring A) : Prop where
  hausdorff : IsHausdorff (powerIdeal p A) A
  exists_sum {x : ℕ → A} (hx : Growth S x) : ∃ a, HasDigits p x a

namespace WeaklyComplete

lemma of_adicComplete (p : ℕ) (S : Subring A) [IsAdicComplete (powerIdeal p A) A] :
    WeaklyComplete p S :=
  ⟨inferInstance, fun _ => ModPower.exists_limit (Digits.compatible_read ..)⟩

variable {p : ℕ}

lemma adicComplete (h : WeaklyComplete p (⊤ : Subring A)) :
    IsAdicComplete (powerIdeal p A) A := by
  have := h.hausdorff
  have : IsPrecomplete (powerIdeal p A) A := by
    rw [ModPower.precomplete_iff]
    intro f hf
    obtain ⟨x,hx⟩ := Digits.exists_read hf
    obtain ⟨a,ha⟩ := h.exists_sum (Growth.top x)
    exact ⟨a, fun n => (ha n).trans (hx n).symm⟩
  exact { }

lemma mono (h : WeaklyComplete p S) {U : Subring A} (he : U ≤ S) : WeaklyComplete p U :=
  ⟨h.hausdorff, fun hx => h.exists_sum (hx.map (RingHom.id _) he)⟩

lemma isUnit (h : WeaklyComplete p S) (a : A) : IsUnit (1 - (p:A)*a) := by
  have := h.hausdorff
  obtain ⟨b,hb⟩ := h.exists_sum (Growth.geom S a)
  apply IsUnit.of_mul_eq_one b
  apply ModPower.ext p
  intro n
  rw [map_mul, hb, Digits.read, ← map_mul, Digits.cut]
  simp_rw [← mul_pow]
  rw [mul_neg_geom_sum, map_sub, mul_pow, Digits.map_pmul, ModPower.pow_eq_zero, zero_mul, sub_zero]

lemma mem_jacobson (h : WeaklyComplete p S) :
    (p:A) ∈ (⊥ : Ideal A).jacobson := by
  rw [Ideal.mem_jacobson_bot]
  intro a
  rw [add_comm, ← sub_neg_eq_add, ← mul_neg]
  exact h.isUnit _

lemma isUnit_of_mk (h : WeaklyComplete p S) {a : A} (ha : IsUnit (ModPower.mk p 1 a)) :
    IsUnit a := by
  obtain ⟨y,hy⟩ := ha.exists_right_inv
  obtain ⟨b,rfl⟩ := ModPower.mk_surjective p 1 y
  have : (p:A) ∣ 1 - a*b := by
    simpa only [pow_one] using (ModPower.mk_eq_mk p (n := 1) (x := 1) (y := a*b)).mp
      (by rw [map_one, map_mul, hy])
  obtain ⟨t,ht⟩ := this
  have := h.isUnit t
  rw [← ht, sub_sub_cancel] at this
  exact isUnit_of_mul_isUnit_left this

end WeaklyComplete
end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer
