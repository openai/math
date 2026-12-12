module

public import OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow.Width
public import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.Profiles
public import OAI.NumberTheory.Transcendence.MixedTate.Obstruction.RelaySpec

/-!
# Pairing two routing kernels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow

open Tensor Tensor.Flat TensorCost
open scoped Classical RealInnerProductSpace

open Reso

theorem ready_pre {A B : Reso} {p c : ℝ} (h : A.Gives B 0 0)
    (g : B.Ready p c) : A.Ready p c := by
  intro ε he
  obtain ⟨C, q, d, e⟩ := g ε he
  exact ⟨C, q, d, e.mono fun n r => r.pre (h.pow0 n)⟩

theorem ready_mul {A B : Reso} {p q a b : ℝ}
    (h : A.Ready p a) (g : B.Ready q b) : (A.mul B).Ready (p+q) (a+b) := by
  intro ε he
  obtain ⟨C, r, d, e⟩ := h _ (half_pos he)
  obtain ⟨D, s, t, f⟩ := g _ (half_pos he)
  refine ⟨_, _, d.mul t, ?_⟩
  filter_upwards [e, f] with n u v
  have sp := (Gives.equiv (A := (A.mul B).pow n) (B := (A.pow n).mul (B.pow n))
    (Equiv.arrowProdEquivProdArrow ..) (fun _ _ _ e => ⟨fun i => (e i).1, fun i => (e i).2⟩)
    (fun x => Finset.prod_mul_distrib (s := Finset.univ)
      (f := fun i => A.T (x i).1) (g := fun i => B.T (x i).2))).1
  exact (((u.mul v).pre sp).post (Gives.fold_mul ..)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))

section

variable {X : Type} [Fintype X]

/-- Second half of a protocol. -/
def Cash (L : Layout Plane X) (P : X → ℂ) (gain upgrade mass : ℝ) : Prop :=
  ∃ (A : Reso) (w : ℝ) (m : X × A.X → ℂ),
    A.Ready w upgrade ∧
    (∀ p, m p ∈ ints) ∧
    FTP (L.prod A.L) m (w - gain) ∧
    (∀ y, ∑ x, P x * m (x, y) = A.T y) ∧
    ∑ y, ∑ x, ‖m (x, y)‖ ≤ (2:ℝ)^mass

lemma Cash.mono {L : Layout Plane X} {P : X → ℂ} {g u m g' u' m' : ℝ}
    (h : Cash L P g u m) (hg : g' ≤ g) (hu : u ≤ u') (hm : m ≤ m') :
    Cash L P g' u' m' := by
  obtain ⟨A, w, k, r, i, p, s, b⟩ := h
  exact ⟨A, w, k, r.mono le_rfl hu, i,
    flatTest_iff.mpr (fun v hv => (flatTest_iff.mp p v hv).mono (sub_le_sub_left hg _)), s,
    b.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hm)⟩

variable {Y B : Type}

namespace Pair

variable (P : X → ℂ) (k : B → X × Y → ℂ) (a b : B → ℝ)

def act (i : B) (y : Y) := ∑ x, P x * k i (x, y)

def term (ij : B × B) : X × (Y × Y) → ℂ :=
  if a ij.1 + b ij.2 ≤ a ij.2 + b ij.1 then
    fun z => k ij.1 (z.1, z.2.1) * act P k ij.2 z.2.2

  else fun z => k ij.2 (z.1, z.2.2) * act P k ij.1 z.2.1

lemma entry_int (kp : ∀ i xy, k i xy ∈ ints) (pp : ∀ x, P x ∈ ints)
    (ij z) : term P k a b ij z ∈ ints := by
  have ac i y : act P k i y ∈ ints :=
    Subring.sum_mem _ (fun _ _ => mul_mem (pp _) (kp ..))
  unfold term; split <;> exact mul_mem (kp ..) (ac ..)

lemma entry_action (ij : B × B) (u v : Y) :
    ∑ x, P x * term P k a b ij (x, u, v) = act P k ij.1 u * act P k ij.2 v := by
  unfold term
  split
  · simp only [← mul_assoc, ← Finset.sum_mul]; rfl
  · simp only [← mul_assoc, ← Finset.sum_mul]; exact mul_comm ..

lemma entry_bound (pp : ∀ x, ‖P x‖ ≤ 1) (ij : B × B) (u v : Y) :
    ∑ x, ‖term P k a b ij (x, u, v)‖ ≤
    (∑ x, ‖k ij.1 (x, u)‖) * (∑ x, ‖k ij.2 (x, v)‖) := by
  have ac i y : ‖act P k i y‖ ≤ ∑ x, ‖k i (x, y)‖ := by
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (pp x)
  unfold term
  split <;> simp only [norm_mul, ← Finset.sum_mul]
  · exact mul_le_mul_of_nonneg_left (ac ..) (by positivity)
  · exact (mul_le_mul_of_nonneg_left (ac ..) (by positivity)).trans (mul_comm ..).le

lemma entry_cost [Nonempty X] [Finite Y] [Nonempty Y] {L M : Layout Plane X}
    {N : Layout Plane Y} {v : Profile} {p c : ℝ}
    (ka : ∀ i, Cost v (L.prod N) (k i) (a i))
    (kb : ∀ i, Cost v (M.prod N) (k i) (b i))
    (kc : ∀ i, (a i + b i)/2 ≤ c)
    (pp : Cost v M P p)
    (ij) : Cost v (L.prod (N.prod N)) (term P k a b ij) (2*c + p) := by
  have ac i : Cost v N (act P k i) (p + b i) := pp.act (kb i)
  have fst := L.local_fst (N.prod N)
  have l := (N.local_fst N).comp (L.local_snd _)
  have r := (N.local_snd N).comp (L.local_snd _)
  unfold term
  split
  · exact (((ka ij.1).pull (fst.prod l)).mul ((ac ij.2).pull r)).mono (by linarith [kc ij.1, kc ij.2])
  · exact (((ka ij.2).pull (fst.prod r)).mul ((ac ij.1).pull l)).mono (by linarith [kc ij.1, kc ij.2])

variable [Fintype B]

lemma total_bound [Fintype Y] {m : ℝ} (pp : ∀ x, ‖P x‖ ≤ 1)
    (h : ∑ i, ∑ u, ∑ x, ‖k i (x, u)‖ ≤ (2:ℝ)^m) :
    ∑ y, ∑ x, ‖(∑ ij, term P k a b ij) (x, y)‖ ≤ (2:ℝ)^(2*m) := by
  rw [two_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]

  apply le_trans _ (mul_le_mul h h (by positivity) (by positivity))
  rw [Finset.sum_comm (f := fun i u => ∑ x, ‖k i (x, u)‖), Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum fun v _ => ?_)
  simp only [Finset.sum_apply]
  refine (Finset.sum_le_sum fun x _ => norm_sum_le ..).trans ?_
  rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum fun j _ => entry_bound P k a b pp ..)

end Pair

open Pair

variable [Nonempty X] [Fintype B] [Nonempty B]

/-- Exchange lemma. A tensor `P` at layouts `L` and `M`.
It can be manufactured (`supplied`) at `M`.
A sum of kernel branches `k` takes `P` to a valuable resource `A`.
Each branch has its own pair of price bounds in the two layouts; they
satisfy a common budget only **on average** over the two layouts.

We can actually take the average! Pair two branch expansions. Assign
each pair's two inputs to layouts in the cheaper of the two permutations.
Obtain an integral, norm-controlled kernel taking `P` at `L` to two copies
of `A`; paying supply cost, two averaged costs and sum overhead.
-/
lemma exchange {L M : Layout Plane X} {P : X → ℂ}
    {p c val u m : ℝ} {S : Finset Plane}
    (supplied : FTP M P p) (bd : ∀ x, ‖P x‖ ≤ 1) (int : ∀ x, P x ∈ ints)
    (ls : L.supp ⊆ S)
    (A : Reso) (ready : A.Ready val u) (rs : A.L.supp ⊆ S)
    (k : B → X × A.X → ℂ) (ki : ∀ i z, k i z ∈ ints)
    (send : ∀ y, ∑ x, P x * ∑ i, k i (x, y) = A.T y)
    (mass : ∑ i, ∑ y, ∑ x, ‖k i (x, y)‖ ≤ (2:ℝ)^m)
    (price : ∀ i, ∃ a b, FTP (L.prod A.L) (k i) a ∧ FTP (M.prod A.L) (k i) b ∧
      (a+b)/2 ≤ c) :

    Cash L P (2*(val - c - width S * bits B) - p) (2*u) (2*m) := by
  choose a b ka kb kc using price
  rw [two_mul u]
  refine ⟨A.mul A, val+val, (∑ ij, term P k a b ij : X × A.X × A.X → ℂ),
    ready_mul ready ready, ?_, ?_, ?_,
    total_bound P k a b bd mass⟩
  · intro (z : X × A.X × A.X); rw [Finset.sum_apply]
    exact Subring.sum_mem _ (fun ij _ => entry_int P k a b ki int ij z)
  · refine flatTest_iff.mpr fun v hv => ?_
    have ls' : (L.prod (A.L.prod A.L)).supp ⊆ S :=
      (Layout.supp_prod ..).trans (Set.union_subset ls
        ((Layout.supp_prod ..).trans (Set.union_subset rs rs)))
    refine (Cost.sum ls' (entry_cost P k a b (fun i => flatTest_iff.mp (ka i) v hv)
      (fun i => flatTest_iff.mp (kb i) v hv) kc (flatTest_iff.mp supplied v hv))).mono ?_
    rw [hv.overhead, bits_prod]
    exact le_of_eq (by ring)
  · have tr y : ∑ i, act P k i y = A.T y := by
      rw [← send]
      simp only [act, Finset.mul_sum]
      exact Finset.sum_comm
    rintro ⟨y, z⟩
    change ∑ x, P x * (∑ ij, term P k a b ij) (x, y, z) = A.T y * A.T z
    simp only [Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [entry_action, Fintype.sum_prod_type, ← tr, Finset.sum_mul_sum]

end

namespace Mid

open MixedTate.Obstruction.Relay

abbrev Letters (n : ℕ) := Fin (2^(n^30))

abbrev Box (n) := Device n (Letters n)

lemma boxes (relay : Principle) (n : ℕ) (hn : 10^8 ≤ (n:ℝ)) : Nonempty (Box n) :=
  relay n hn _ (Fintype.card_fin _)

variable {n : ℕ}

def center (u : Bool → Plane) := midpoint ℝ (u false) (u true)

lemma center_dist (u : Bool → Plane) (b) :
    dist (u b) (center u) = dist (u false) (u true) / 2 := by
  rw [center]
  cases b
  · rw [dist_left_midpoint]; norm_num; ring
  · rw [midpoint_comm, dist_left_midpoint, dist_comm]; norm_num; ring

variable (D : Box n)

def value (u : Bool → Plane) := dist (u false) (u true) * bits D.C

def cat (u : Bool → Plane) := Layout.wire (u false) (u true) D.C

def bundle (u : Bool → Plane) (b) :=
  (Layout.wire (u b) (center u) (Letters n)).prod (cat D u)

def part (i : D.Branch) (z : (Letters n × Letters n) × (D.C × D.C)) : ℂ := D.T i z

lemma price {r : ℝ} (hr : 0 < r) (i : D.Branch) (u : Bool → Plane)
    (hu : ∀ b, ‖u b‖ ≤ r) :
    ∃ w : Bool → ℝ,
      (w false + w true)/2 ≤ value D u + r*n^2 ∧
      ∀ b, FTP (bundle D u b) (part D i) (w b) := by
  have d (x y : Plane) : dist (r⁻¹ • x) (r⁻¹ • y) = dist x y / r := by
    rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]; ring
  obtain ⟨w, c, h⟩ := D.price i (fun b => r⁻¹ • u b) (r⁻¹ • center u)
    (fun b => by rw [d, d, center_dist]; ring)
    (by rw [d, div_le_iff₀ hr]; linarith [dist_le_norm_add_norm (u false) (u true), hu false, hu true])

  refine ⟨fun b => r * w b, ?_, fun b => ?_⟩
  · rw [d] at c
    rw [← mul_add, mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left c hr.le).trans ?_
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hr.ne']
    exact le_rfl
  have tr := (h b).map (fun x => r • x) hr.le
    (fun s t => by rw [dist_smul₀, Real.norm_of_nonneg hr.le])
  simp only [Layout.wire, Layout.map_prod, Layout.map_atom, smul_inv_smul₀ hr.ne'] at tr
  exact flatTest_iff.mpr fun _ hv => hv.good.tp tr

lemma part_sum (x y : Letters n) (z : D.C × D.C) :
    ∑ i, part D i ((x, y), z) = if x = y then wire D.C ℂ z else 0 := by
  simp only [part, ← Int.cast_sum, ← Finset.sum_apply, D.sum, tmul, wire]
  split <;> simp

def total := ∑ i, ∑ z, ‖part D i z‖
def load := Real.logb 2 (total D + 1)

lemma total_nn : 0 ≤ total D := by unfold total; positivity
lemma load_nn : 0 ≤ load D :=
  Real.logb_nonneg (by norm_num) (le_add_of_nonneg_left (total_nn _))

/-! ## Product routing -/

variable {J : Type} (X : J → Type)

/-- Resource located pointwise. -/
def obj [Fintype J] [DecidableEq J] [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (s : J → Plane) (P : (∀ j, X j) → ℂ) : Reso where
  X := ∀ j, X j
  L := Layout.pi fun j => Layout.atom (s j) (X j)
  T := P

variable {X} [Fintype J]
variable (emb : ∀ j, X j ↪ Letters n)

def pack (z : (∀ j, X j) × (∀ j, X j) × (J → D.C × D.C)) (j) :=
  ((emb j (z.1 j), emb j (z.2.1 j)), z.2.2 j)

def kernel (i : J → D.Branch) (z) := ∏ j, part D (i j) (pack D emb z j)

lemma kernel_int (i z) : kernel D emb i z ∈ ints :=
  Subring.prod_mem _ fun _ _ => ⟨_, rfl⟩

variable [DecidableEq J]

lemma kernel_sum (x y z) :
    ∑ i, kernel D emb i (x, y, z) = if x = y then ∏ j, wire D.C ℂ (z j) else 0 := by
  unfold kernel
  rw [← Fintype.prod_sum (fun j i => part D i (pack D emb (x, y, z) j))]
  simp only [pack, part_sum, EmbeddingLike.apply_eq_iff_eq]
  split
  next e => simp [e]
  next ne =>
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ne
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

variable [∀ j, Fintype (X j)]

lemma mass :
    ∑ i, ∑ y, ∑ x, ‖kernel D emb i (x, y)‖ ≤ (2:ℝ)^(load D * Fintype.card J) := by
  rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2), load, Real.rpow_logb
    (by norm_num) (by norm_num) (add_pos_of_nonneg_of_pos (total_nn D) zero_lt_one)]
  apply le_trans _ (pow_le_pow_left₀ (total_nn _) (le_add_of_nonneg_right zero_le_one) _)
  rw [← Finset.card_univ, ← Finset.prod_const, total, Fintype.prod_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', Fintype.prod_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image (pack D emb))) (fun _ _ _ => by positivity))
  have hi : Function.Injective (pack D emb) := by
    rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ e
    simp only [pack, funext_iff, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq,
      forall_and] at e ⊢
    tauto
  rw [Finset.sum_image hi.injOn]
  simp only [kernel, norm_prod]
  exact le_rfl

variable [∀ j, Nonempty (X j)]
variable (u : J → Bool → Plane) (P : (∀ j, X j) → ℂ)

def side (b) := (obj X (fun j => u j b) P).L
def middle := obj X (fun j => center (u j)) P
def cats := Reso.pi fun j => Cap.edge (u j false) (u j true) D.C
def out := (middle u P).mul (cats D u)
def refund := ∑ j, value D (u j)

lemma done : (cats D u).Done (refund D u) :=
  Done.pi fun _ => Cap.edge_done ..

lemma ready {v w : ℝ} (h : (middle u P).Ready v w) :
    (out D u P).Ready (v + refund D u) w := by
  simpa only [add_zero, out] using ready_mul h (Ready.of_done (Gives.refl _) (done D u))

lemma send (y : (∀ j, X j) × (J → D.C × D.C)) :
    ∑ x, P x * ∑ i, kernel D emb i (x, y) = (out D u P).T y := by
  obtain ⟨y, z⟩ := y
  simp_rw [kernel_sum, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

lemma costs {r : ℝ} (hr : 0 < r) (hu : ∀ j b, ‖u j b‖ ≤ r) (i) :
    ∃ a b,
      FTP ((side u P false).prod (out D u P).L) (kernel D emb i) a ∧
      FTP ((side u P true).prod (out D u P).L) (kernel D emb i) b ∧
      (a+b)/2 ≤ refund D u + Fintype.card J * (r*n^2) := by
  choose w c f using fun j => price D hr (i j) (u j) (hu j)
  have y (b) : FTP ((side u P b).prod (out D u P).L) (kernel D emb i) (∑ j, w j b) := by
    have loc : ((side u P b).prod (out D u P).L).Local
        (Layout.pi (fun j => bundle D (u j) b)) (pack D emb) :=
      fun _ _ _ e j => ⟨⟨fun h => congrArg (emb j) (e.1 j h),
        fun h => congrArg (emb j) (e.2.1 j h)⟩, e.2.2 j⟩
    exact flatTest_iff.mpr (fun v hv => (Cost.pi fun j => flatTest_iff.mp (f j b) v hv).pull loc)
  refine ⟨_, _, y _, y _, ?_⟩
  simpa [refund, ← Finset.sum_div, Finset.sum_add_distrib] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => c j)

lemma support {r : ℝ} (hu : ∀ j b, ‖u j b‖ ≤ r) :
    (side u P false).supp ∪ (out D u P).L.supp ⊆ {x | ‖x‖ ≤ r} := by
  have spot (x : Plane) (hx : ‖x‖ ≤ r) (Y : Type) :
      (Layout.atom x Y).supp ⊆ {x | ‖x‖ ≤ r} :=
    (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hx)
  have yc (j) : ‖center (u j)‖ ≤ r := by
    rw [center, midpoint_eq_smul_add, norm_smul]
    norm_num
    linarith [norm_add_le (u j false) (u j true), hu j false, hu j true]
  apply Set.union_subset
  · exact (Layout.supp_pi _).trans (Set.iUnion_subset fun j => spot _ (hu j false) _)
  refine (Layout.supp_prod _ _).trans (Set.union_subset ?_ ?_)
  · exact (Layout.supp_pi _).trans (Set.iUnion_subset fun j => spot _ (yc j) _)
  exact (Layout.supp_pi _).trans (Set.iUnion_subset fun j =>
    (Layout.supp_prod _ _).trans (Set.union_subset (spot _ (hu j false) _) (spot _ (hu j true) _)))

include emb

open scoped Real

/-- Midpoint routing. If `P` at centers is upgradable for `v` and at side 1
can be supplied at `p`, then `P` at side 0 supports a protocol for
`2*v-p` less a midpoint error proportional to number of legs. -/
theorem route {r p v w : ℝ} (hr : 0 < r) (hu : ∀ j b, ‖u j b‖ ≤ r)
    (pr : FTP (side u P true) P p)
    (up : (middle u P).Ready v w)
    (bin : ∀ x, P x = 0 ∨ P x = 1) :
    Cash (side u P false) P
      (2*v - p - 2*(1+π)*r*n^2*Fintype.card J)
      (2*w) (2*(load D * Fintype.card J)) := by
  have bd x : ‖P x‖ ≤ 1 := by rcases bin x with h|h <;> simp [h]
  have int x : P x ∈ ints := by rcases bin x with h|h <;> simp [h]
  have fin := (side u P false).finite_supp.union (out D u P).L.finite_supp
  refine (exchange (S := fin.toFinset) pr bd int
    (by rw [Set.Finite.coe_toFinset]; exact Set.subset_union_left)
    _ (ready D u P up)
    (by rw [Set.Finite.coe_toFinset]; exact Set.subset_union_right)
    _ (kernel_int D emb) (send D emb u P) (mass D emb)
    (costs D emb u P hr hu)).mono ?_ le_rfl le_rfl

  have wb := width_bound hr.le (S := fin.toFinset)
    (fun x hx => support D u P hu (fin.mem_toFinset.mp hx))
  have bb : bits (J → D.Branch) ≤ Fintype.card J * (n:ℝ)^2 := by
    rw [bits_fun, Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_left D.size (Nat.cast_nonneg _)
  linarith only [mul_le_mul wb bb (bits_nonneg _) (mul_nonneg Real.pi_pos.le hr.le)]

end Mid
end OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow
