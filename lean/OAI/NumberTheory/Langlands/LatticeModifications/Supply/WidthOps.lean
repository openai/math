module

public import Mathlib.Algebra.Order.Pi
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Stock

/-!
# Rational width calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

open Filter Topology

theorem factorial_pos (n : ℕ) : (0 : ℚ) < n.factorial :=
  Nat.cast_pos.mpr (Nat.factorial_pos n)

theorem mesh_pos (n : ℕ) : 0 < mesh n := inv_pos.mpr (factorial_pos n)

theorem mesh_le_one (n : ℕ) : mesh n ≤ 1 := by
  rw [mesh, inv_le_one₀ (factorial_pos n)]
  exact_mod_cast Nat.factorial_pos n

namespace Aligned

variable {x y : ℚ} {m n : ℕ}

theorem zero (n : ℕ) : Aligned n 0 := ⟨0,by simp⟩
theorem step (n : ℕ) : Aligned n (mesh n) := ⟨1,by simp⟩

theorem intCast (n : ℕ) (z : ℤ) : Aligned n (z : ℚ) :=
  ⟨z*n.factorial,by simp [mesh,(factorial_pos n).ne']⟩

theorem natCast (n k : ℕ) : Aligned n (k : ℚ) := by simpa using intCast n k

theorem one (n : ℕ) : Aligned n 1 := by simpa using natCast n 1

theorem add (a : Aligned n x) (b : Aligned n y) : Aligned n (x+y) := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  exact ⟨i+j,by simp [add_mul]⟩

theorem neg (a : Aligned n x) : Aligned n (-x) := by
  obtain ⟨i,rfl⟩ := a
  exact ⟨-i,by simp⟩

theorem sub (a : Aligned n x) (b : Aligned n y) : Aligned n (x-y) := by
  rw [sub_eq_add_neg]; exact a.add b.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℚ} (a : ∀ i ∈ s, Aligned n (f i)) :
    Aligned n (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) (zero _) a

private theorem coarse {q : ℕ} {i : ℤ} (hq : q ∣ n.factorial) (h : x*(q : ℚ) = i) :
    Aligned n x := by
  obtain ⟨k,hk⟩ := hq
  refine ⟨i*k, ?_⟩
  rw [mesh, ← div_eq_mul_inv, eq_div_iff (factorial_pos n).ne', hk]
  push_cast
  rw [← mul_assoc, h]

theorem mono (a : Aligned m x) (h : m ≤ n) : Aligned n x := by
  obtain ⟨i,rfl⟩ := a
  apply coarse (i := i) (Nat.factorial_dvd_factorial h)
  simp [mesh,(factorial_pos m).ne']

theorem den (h : x.den ≤ n) : Aligned n x :=
  coarse (Nat.dvd_factorial x.den_pos h) (Rat.mul_den_eq_num _)

theorem eventually_aligned (x : ℚ) : ∀ᶠ n in atTop, Aligned n x :=
  (eventually_ge_atTop x.den).mono fun _ => den

theorem floor (a : Aligned n x) (h : 0 ≤ x) :
    (⌊x*n.factorial⌋₊ : ℚ)*mesh n = x := by
  obtain ⟨i,rfl⟩ := a
  have hz : 0 ≤ (i : ℚ) := nonneg_of_mul_nonneg_left h (mesh_pos _)
  have hi : ((i.toNat : ℕ) : ℚ) = i := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ i by exact_mod_cast hz)
  simp [mesh,(factorial_pos n).ne',← hi]

theorem mesh_le (a : Aligned n x) (h : 0 < x) : mesh n ≤ x := by
  obtain ⟨i,rfl⟩ := a
  have : 0 < (i : ℚ) := pos_of_mul_pos_left h (mesh_pos _).le
  have li : 1 ≤ i := by exact_mod_cast this
  exact le_mul_of_one_le_left (mesh_pos _).le (by exact_mod_cast li)

theorem token {t : Token} (h : t.addr.n ≤ n) (c) : Aligned n (t.width c) := by
  unfold Token.width
  split
  · cases t.kind with
    | step => dsimp; split; exact (step _).mono h; exact zero _
    | dust => dsimp; split; exact (one _).neg; exact zero _
    | mark => exact zero _
  · exact zero _

theorem width {A : Tokens} (h : ∀ t ∈ A, t.addr.n ≤ n) (c) : Aligned n (A.width c) :=
  sum (fun _ a => token (h _ a) c)

end Aligned

variable {F : Face}

theorem Face.supports.aligned {x : Col → ℚ} (a : F.supports x) :
    ∀ᶠ n in atTop, ∀ c, Aligned n (x c) := by
  have h : ∀ᶠ n in atTop, ∀ c ∈ F, Aligned n (x c) :=
    (eventually_all_finset _).mpr fun c _ => Aligned.eventually_aligned _
  filter_upwards [h] with n hn c
  by_cases g : c ∈ F
  · exact hn c g
  · rw [a c g]
    exact .zero _

theorem Token.abs_width (t : Token) (c) : |t.width c| ≤ 1 := by
  unfold Token.width
  split
  · cases t.kind with
    | step =>
      dsimp; split
      · rw [abs_of_pos (mesh_pos _)]; exact mesh_le_one _
      · simp
    | dust => dsimp; split <;> simp
    | mark => simp
  · simp

theorem Tokens.abs_width (A : Tokens) (c) : |A.width c| ≤ A.card := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s:=A) (fun t _ => Token.abs_width t c)

variable {I : Type} {U : UFrame I} {l : I → Lane}

theorem Leading.growing {K} (h : Leading U K F l) : Growing U l := h.1

theorem Heading.leading {K} (h : Heading U K F l) : Leading U K F l :=
  ⟨h.1,h.2.mono fun _ hi => hi.toLeads⟩

theorem Leading.grid {K} (h : Leading U K F l) {A : I → Tokens}
    (a : ∀ᶠ i in U.f, A i ⊆ (K i).tokens) :
    ∀ᶠ i in U.f, ∀ c, Aligned (l i).n ((A i).width c) := by
  filter_upwards [h.2,a] with i hi a
  exact Aligned.width (fun _ t => hi.le _ (a t))

namespace Approaches

variable {G : Face} {y z : I → Col → ℚ} {x w : Col → ℚ}

theorem const (a : F.supports x) : Approaches U F (fun _ => x) x :=
  ⟨a,Eventually.of_forall fun _ => a, Eventually.of_forall fun _ => le_rfl,tendsto_const_nhds⟩

theorem congr (a : Approaches U F y x) (e : y =ᶠ[U.f] z) : Approaches U F z x :=
  ⟨a.supports, by filter_upwards [a.current,e] with i h g; rwa [← g],
   by filter_upwards [a.le,e] with i h g; rwa [← g],a.tendsto.congr' e⟩

theorem enlarge (a : Approaches U F y x) (s : F ⊆ G) : Approaches U G y x :=
  ⟨a.supports.mono s, a.current.mono (fun _ h => h.mono s),a.le,a.tendsto⟩

theorem add (a : Approaches U F y x) (b : Approaches U F z w) :
    Approaches U F (fun i => y i+z i) (x+w) :=
  ⟨a.supports.add b.supports,a.current.mp (b.current.mono fun _ q p => p.add q),
   a.le.mp (b.le.mono fun _ q p => add_le_add p q),a.tendsto.add b.tendsto⟩

theorem union {A B : I → Tokens} (a : HasWidth U F A x) (b : HasWidth U F B w)
    (d : ∀ᶠ i in U.f, Disjoint (A i) (B i)) :
    HasWidth U F (fun i => A i ∪ B i) (x+w) :=
  (a.add b).congr (d.mono fun _ h => (Tokens.width_union h).symm)

theorem union_zero {A B : I → Tokens} (a : HasWidth U F A x) (b : HasWidth U F B 0)
    (d : ∀ᶠ i in U.f, Disjoint (A i) (B i)) :
    HasWidth U F (fun i => A i ∪ B i) x := by
  simpa using a.union b d

theorem sup (a : Approaches U F y x) (b : Approaches U F z w) :
    Approaches U F (fun i => y i ⊔ z i) (x ⊔ w) :=
  ⟨a.supports.sup b.supports,a.current.mp (b.current.mono fun _ q p => p.sup q),
   a.le.mp (b.le.mono fun _ q p => sup_le_sup p q),
   tendsto_pi_nhds.mpr fun c => (tendsto_pi_nhds.mp a.tendsto c).max (tendsto_pi_nhds.mp b.tendsto c)⟩

theorem le_of_le (a : Approaches U F y x) (b : Approaches U F z w)
    (h : ∀ᶠ i in U.f, y i ≤ z i) : x ≤ w := le_of_tendsto_of_tendsto a.tendsto b.tendsto h

end Approaches

variable {x : Col → ℚ} {y : I → Col → ℚ}

theorem bounded_col (a : ∀ᶠ i in U.f, F.supports (y i)) (h : Tendsto y U.f (𝓝 x)) :
    ∃ R : ℕ, ∀ᶠ i in U.f, ∀ c, |y i c| ≤ R := by
  let R := F.sup fun c => ⌈|x c|⌉₊
  have e : ∀ᶠ i in U.f, ∀ c ∈ F, |y i c| < (R+1 : ℕ) := by
    apply (eventually_all_finset _).mpr
    intro c cF
    have ec : |x c| < (R+1 : ℕ) := (Nat.le_ceil _).trans_lt (by
      have : ⌈|x c|⌉₊ ≤ R := Finset.le_sup (f:=fun c => ⌈|x c|⌉₊) cF
      exact_mod_cast Nat.lt_succ_of_le this)
    exact (tendsto_pi_nhds.mp h c).abs.eventually (gt_mem_nhds ec)
  use R+1
  filter_upwards [a,e] with i ai ei c
  by_cases g : c ∈ F
  · exact (ei c g).le
  · rw [ai c g, abs_zero]
    exact Nat.cast_nonneg _

theorem Wallet.of_tendsto (g : Growing U l)
    (a : ∀ᶠ i in U.f, F.supports (y i))
    (h : ∀ᶠ i in U.f, ∀ c, Aligned (l i).n (y i c))
    (t : Tendsto y U.f (𝓝 x)) : Wallet U F l y := by
  refine ⟨a,h,?_⟩
  obtain ⟨R,b⟩ := bounded_col a t
  filter_upwards [g.eventually (eventually_ge_atTop R),b] with i n b c
  exact (b c).trans (Nat.cast_le.mpr n)

theorem Wallet.const (g : Growing U l) (a : F.supports x) : Wallet U F l (fun _ => x) :=
  of_tendsto g (Eventually.of_forall fun _ => a) (g.eventually a.aligned) tendsto_const_nhds

theorem Leading.wallet {K} (h : Leading U K F l) {A : I → Tokens}
    (a : ∀ᶠ i in U.f, A i ⊆ (K i).tokens) (w : HasWidth U F A x) :
    Wallet U F l (fun i => (A i).width) :=
  Wallet.of_tendsto h.1 w.current (h.grid a) w.tendsto

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
