module

public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Degree
public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Law
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-!
# Masked coercivity for arithmetic interpolation

Here we isolate a finite argument which converts bounds on certain averages
of a polynomial into bounds on a full product set, uniformly in the point
configuration and ambient dimension.

* `DegreeLE.subset_bound`: transfer from low-cardinality subsums.
* `MarginalClose.avg_bound`: compare polynomial averages using only low-order
  marginal control.
* Deconvolve a fixed law of shifts from a polynomial, by degree lowering.
* A mask made of many slots allows prescribing an auxiliary grid total while
  inducing the same shift distribution from the perspective of low-degree
  polynomials. `Cube.coercivity` combines masking with deconvolution.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open Finset
open scoped Pointwise

variable {V A K ι : Type*} {n m d : ℕ}

/-! ### Sumsets -/

section
variable [AddCommMonoid V] {s : Set V} {f : A → V}

theorem sum_mem {t : Finset ι} {v : ι → V} (h : ∀ i ∈ t, v i ∈ s) :
    ∑ i ∈ t, v i ∈ #t • s := by
  simpa using Set.finsetSum_mem_finsetSum t (fun _ => s) v h

theorem sum_mem_range (f : A → V) (x : Fin n → A) :
    ∑ i, f (x i) ∈ n • Set.range f :=
  Set.mem_nsmul_iff_sum.mpr ⟨_,fun _ => Set.mem_range_self _,rfl⟩

theorem mem_range_sum {v : V} (h : v ∈ n • Set.range f) :
    ∃ x : Fin n → A, ∑ i, f (x i) = v := by
  obtain ⟨u,hu,rfl⟩ := Set.mem_nsmul_iff_sum.mp h
  choose x e using hu
  exact ⟨x, by simp [e]⟩

theorem add_mem_sum {u v : V} (hu : u ∈ n • s) (hv : v ∈ m • s) :
    u+v ∈ (n+m) • s := by
  rw [add_smul]
  exact Set.add_mem_add hu hv
end

variable [AddCommGroup V] [Module ℂ V] {p : V → ℂ}

/-! ### Subset test -/
namespace DegreeLE

theorem avg (μ : Law A) {f : V → A → ℂ}
    (h : ∀ a, DegreeLE d (fun x => f x a)) :
    DegreeLE d (fun x => μ.avg (f x)) := by
  simp only [Law.avg, Complex.real_smul]
  exact sum fun a _ => (h a).const_smul _

theorem subset_bound (hp : DegreeLE d p) (s : Finset ι) (v : ι → V) {B : ℝ}
    (h : ∀ t ⊆ s, #t ≤ d → ‖p (∑ i ∈ t, v i)‖ ≤ B) :
    ‖p (∑ i ∈ s, v i)‖ ≤ 3 ^ #s * B := by
  classical
  induction s using Finset.induction_on generalizing p d B with
  | empty => simpa using h ∅ (by simp) (by simp)
  | @insert i s hi ih =>
    have h' : ‖p (∑ j ∈ s, v j)‖ ≤ 3 ^ #s * B :=
      ih hp (fun t ht => h t (Subset.trans ht (subset_insert ..)))
    rw [sum_insert hi, card_insert_of_notMem hi, pow_succ]
    have h'' : ‖p (v i + ∑ j ∈ s, v j) - p (0 + ∑ j ∈ s, v j)‖ ≤ 3 ^ #s * (B+B) := by
      rcases d with _|d
      · rw [zero_iff.mp hp _ (0 + ∑ j ∈ s, v j), sub_self, norm_zero, mul_add]
        exact add_nonneg ((norm_nonneg _).trans h') ((norm_nonneg _).trans h')
      refine ih (hp.diff _ _) (fun t ht hd => ?_)
      have hit : i ∉ t := fun hi' => hi (ht hi')
      rw [← sum_insert hit, zero_add]
      exact (norm_sub_le ..).trans (add_le_add
        (h _ (insert_subset_insert _ ht) (by rw [card_insert_of_notMem hit]; omega))
        (h _ (Subset.trans ht (subset_insert ..)) (by omega)))
    rw [zero_add] at h''
    exact ((norm_le_norm_sub_add ..).trans (add_le_add h'' h')).trans_eq (by ring)

theorem sumset_bound (hp : DegreeLE d p) {s : Set V} (hs : 0 ∈ s) {B : ℝ}
    (h : ∀ v ∈ d • s, ‖p v‖ ≤ B) :
    ∀ v ∈ n • s, ‖p v‖ ≤ 3 ^ n * B := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := Set.mem_nsmul_iff_sum.mp hv
  simpa using hp.subset_bound univ x (fun _ _ hd =>
    h _ (Set.nsmul_subset_nsmul_right hs hd (sum_mem fun _ _ => hx _)))

/-! ### Deconvolving a fixed shift law -/

/-- A coarse constant for deconvolution. Only its dependence on `n` and `d`
matters here. -/
def loss (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | d+1 => loss n d * (3 ^ (n+d) + 3 ^ (n+d)) + 1

theorem loss_pos (n d : ℕ) : 0 < loss n d := by
  induction d with
  | zero => simp [loss]
  | succ d ih => rw [loss]; positivity

/-- If the averages of `p` are small for shifts by up to d labels, `p` is
uniformly small on sums of up to n labels. -/
theorem deconvolve (hp : DegreeLE d p) {s : Set V} (hs : 0 ∈ s)
    (μ : Law V) (hμ : ∀ y ∈ μ.supp, y ∈ n • s)
    {B : ℝ}
    (h : ∀ v ∈ d • s, ‖μ.avg (fun y => p (v + y))‖ ≤ B) :
    ∀ v ∈ n • s, ‖p v‖ ≤ loss n d * B := by
  induction d generalizing p B with
  | zero =>
    intro v _
    rw [loss, one_mul, ← μ.avg_const (p v), Law.avg_congr
      (g := fun y => p (0+y)) (fun _ _ => zero_iff.mp hp _ _)]
    exact h 0 (Set.zero_mem_nsmul hs)
  | succ d ih =>
    have deg : DegreeLE (d+1) (fun v => μ.avg (fun y => p (v + y))) :=
      avg μ (fun _ => hp.pre (id.add (const _)))
    have b := deg.sumset_bound (n := n+d) hs h
    intro v hv
    have b0 : ‖μ.avg p‖ ≤ B := by simpa using h 0 (Set.zero_mem_nsmul hs)
    rw [loss, add_mul, one_mul, mul_assoc, add_mul]
    refine (norm_le_norm_sub_add _ (μ.avg p)).trans (add_le_add ?_ b0)
    rw [← μ.avg_const (p v), ← Law.avg_sub]
    refine μ.norm_avg_le (fun w hw => ?_)
    rw [← add_zero v, ← add_zero w]
    refine ih (hp.diff v w) ?_ 0 (Set.zero_mem_nsmul hs)
    intro z hz
    simp only [Law.avg_sub, ← add_assoc]
    exact (norm_sub_le ..).trans (add_le_add (b _ (add_mem_sum hv hz))
      (b _ (add_mem_sum (hμ _ hw) hz)))

end DegreeLE

/-! ### Low-order marginals -/

theorem DegreeLE.subset_avg_bound (hp : DegreeLE d p)
    (μ ν : Law (Fin n → A)) (r : A → V) {B : ℝ}
    (h : ∀ t : Finset (Fin n), #t ≤ d →
      ‖μ.avg (fun x => p (∑ i ∈ t, r (x i))) -
        ν.avg (fun x => p (∑ i ∈ t, r (x i)))‖ ≤ B) :
    ‖μ.avg (fun x => p (∑ i, r (x i))) -
      ν.avg (fun x => p (∑ i, r (x i)))‖ ≤ 3 ^ n * B := by
  have deg : DegreeLE d (fun v : (Fin n → A) → V =>
      μ.avg (fun x => p (v x)) - ν.avg (fun x => p (v x))) :=
    .sub (.avg _ (fun _ => hp.pre (.proj _))) (.avg _ (fun _ => hp.pre (.proj _)))
  simpa only [Finset.sum_apply, card_univ, Fintype.card_fin] using
    deg.subset_bound univ (fun i x => r (x i)) (fun t _ hd => by simpa using h t hd)

/-- Two laws on tuples have close marginals on any at most d coordinates. -/
def MarginalClose (d : ℕ) (ε : ℝ) (μ ν : Law (Fin n → A)) : Prop :=
  ∀ t : Finset (Fin n), #t ≤ d →
    ∀ f : (Fin n → A) → ℂ, DependsOn f t →
      ∀ B : ℝ, 0 ≤ B → (∀ x, ‖f x‖ ≤ B) →
        ‖μ.avg f - ν.avg f‖ ≤ ε * B

theorem MarginalClose.avg_bound {μ ν : Law (Fin n → A)} {ε : ℝ}
    (h : MarginalClose d ε μ ν) (r : A → V) (hr : 0 ∈ Set.range r)
    (hp : DegreeLE d p) {B : ℝ} (hB : ∀ v ∈ n • Set.range r, ‖p v‖ ≤ B) :
    ‖μ.avg (fun x => p (∑ i, r (x i))) -
      ν.avg (fun x => p (∑ i, r (x i)))‖ ≤ 3 ^ n * (ε * B) := by
  have b0 := (norm_nonneg _).trans (hB 0 (Set.zero_mem_nsmul hr))
  refine hp.subset_avg_bound μ ν r (fun t ht => h t ht _ ?_ B b0 ?_)
  · intro x y he
    exact congrArg p (sum_congr rfl fun i hi => congrArg r (he i hi))
  · intro x
    have htn : #t ≤ n := by simpa using card_le_univ t
    exact hB _ (Set.nsmul_subset_nsmul_right hr htn (sum_mem fun _ _ => Set.mem_range_self _))

/-! ### Mask laws -/

theorem mask_laws (G : Type*) [AddCommGroup G] [Finite G] (hd : d < m) :
    ∃ μ : G → Law (Fin m → G),
      (∀ b, ∀ x ∈ (μ b).supp, ∑ i, x i = b) ∧
      ∀ b (t : Finset (Fin m)), #t ≤ d →
        ∀ f : (Fin m → G) → ℂ, DependsOn f t → (μ 0).avg f = (μ b).avg f := by
  classical
  let fiber (b : G) := {x : Fin m → G // ∑ i, x i = b}
  have : NeZero m := ⟨by omega⟩
  have hn (b) : Nonempty (fiber b) := ⟨⟨Pi.single 0 b, by simp [Pi.single_apply]⟩⟩
  let ft (b) : Fintype (fiber b) := Fintype.ofFinite _
  refine ⟨fun b => (Law.uniform (fiber b)).map Subtype.val, ?_, ?_⟩
  · intro b _ hx
    obtain ⟨x,-,rfl⟩ := Law.mem_supp_map.mp hx
    exact x.prop
  · intro b t ht f hf
    obtain ⟨i,-,hi⟩ := exists_mem_notMem_of_card_lt_card
      (show #t < #univ from by simpa using ht.trans_lt hd)
    let e : fiber 0 ≃ fiber b :=
      (Equiv.addRight (Pi.single i b)).subtypeEquiv
        (fun x => by simp [sum_add_distrib, Pi.single_apply])
    rw [Law.avg_map, Law.avg_map, ← Law.avg_equiv e]
    exact Law.avg_congr fun x _ => hf fun j hj => by
      change x.val j = x.val j + (Pi.single i b : Fin m → G) j
      rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj hi), add_zero]

/-- Use masks to randomize a constraint away. Each short sum v requires its
own constraint on the masks, but their shift distribution is the same for
low-degree tests. -/
theorem DegreeLE.mask (hp : DegreeLE d p)
    {G : Type*} [AddCommGroup G] [Finite G] (hd : d < m)
    {s : Set V} (hs : 0 ∈ s) (f : G → V) (hf : ∀ a, f a ∈ s)
    {k : ℕ} (hn : m + k ≤ n)
    (ν : Law V) (hν : ∀ y ∈ ν.supp, y ∈ k • s)
    {B : ℝ}
    (h : ∀ v ∈ d • s, ∃ b, ∀ x : Fin m → G, ∑ i, x i = b →
      ‖ν.avg (fun y => p (v + ∑ i, f (x i) + y))‖ ≤ B) :
    ∀ v ∈ n • s, ‖p v‖ ≤ loss n d * B := by
  obtain ⟨μ, hμ, same⟩ := mask_laws G hd
  refine hp.deconvolve hs
    ((μ 0).bind fun x => ν.map (fun y => ∑ i, f (x i) + y)) ?_ ?_
  · intro _ hx
    simp only [Law.mem_supp_bind, Law.mem_supp_map] at hx
    obtain ⟨x,-,y,hy,rfl⟩ := hx
    exact Set.nsmul_subset_nsmul_right hs hn
      (add_mem_sum (by simpa using sum_mem (t := univ) (fun i _ => hf (x i))) (hν _ hy))
  intro v hv
  obtain ⟨b,hb⟩ := h v hv
  let q u := ν.avg (fun y => p (v+u+y))
  have deg : DegreeLE d q :=
    .avg ν (fun _ => hp.pre (.add (.add (.const _) .id) (.const _)))
  have hq := deg.subset_avg_bound (μ 0) (μ b) f (B := 0) (fun t ht => by
    rw [same b t ht _ (fun _ _ he => congrArg q (sum_congr rfl
      (fun i hi => congrArg f (he i hi)))), sub_self, norm_zero])
  rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at hq
  simp only [Law.avg_bind, Law.avg_map, ← add_assoc]
  change ‖(μ 0).avg (fun x => q (∑ i, f (x i)))‖ ≤ _
  rw [hq]
  exact Law.norm_avg_le _ (fun x hx => hb x (hμ b x hx))

/-! ### Masking grid totals -/

/-- A cube equipped with labels, on a Mesh-N grid [-2N, 2N]. -/
structure Cube (K A : Type*) where
  N : ℕ
  pos : 0 < N
  coord : A → K → ℤ
  bound : ∀ a i, |coord a i| ≤ 2 * N
  full : ∀ x : K → ℤ, (∀ i, |x i| ≤ 2 * N) → ∃ a, coord a = x

namespace Cube

variable (c : Cube K A)

/-- Zero anchor. -/
def p0 : A := (c.full 0 (fun _ => by simp)).choose

theorem coord_p0 : c.coord c.p0 = 0 := (c.full 0 (fun _ => by simp)).choose_spec

open Classical in
theorem flag (i : K) : ∃ a, c.coord a = Pi.single i c.N :=
  c.full _ (fun _ => by rw [Pi.single_apply, abs_le]; split <;> omega)

/-- One of the K other anchors. -/
def pt (i : K) : A :=
  (c.flag i).choose

theorem coord_pt [DecidableEq K] (i : K) :
    c.coord (c.pt i) = Pi.single i c.N := by
  have e : ‹DecidableEq K› = Classical.typeDecidableEq K := Subsingleton.elim _ _
  rw [e]
  exact (c.flag i).choose_spec

/-- Residuals vanish on all anchors. -/
def Anchored (r : A → V) : Prop := r c.p0 = 0 ∧ ∀ i, r (c.pt i) = 0

/- Auxiliary group for the masks: vectors mod N. -/
def reduction : (K → ℤ) →+ (K → ZMod c.N) where
  toFun x i := x i
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

theorem negative_lift (z : K → ZMod c.N) :
    ∃ a, c.reduction (c.coord a) = z ∧ ∀ i, c.coord a i ≤ - (c.N : ℤ) := by
  have : NeZero c.N := ⟨c.pos.ne'⟩
  obtain ⟨a,e⟩ := c.full (fun i => (z i).val - 2 * (c.N : ℤ))
    (fun i => by rw [abs_le]; have := (z i).val_lt; omega)
  refine ⟨a, ?_⟩
  rw [e]
  constructor
  · ext
    simp [reduction]
  · intro i
    have := (z i).val_lt
    dsimp only
    omega

def graph (r : A → V) (a : A) : (K → ℤ) × V := (c.coord a, r a)

omit [Module ℂ V] in
/-- Once a target adjustment is zero mod N and nonnegative, it can be
made exactly by padding with anchors. -/
theorem pad [Finite K] {r : A → V} (hr : c.Anchored r)
    (x : K → ℤ) (hx : c.reduction x = 0)
    (B : ℕ) (hB : ∀ i, 0 ≤ x i ∧ x i ≤ B * c.N) :
    (x, 0) ∈ (Nat.card K * B) • Set.range (c.graph r) := by
  classical
  let := Fintype.ofFinite K
  let s := Set.range (c.graph r)
  have hs : 0 ∈ s := ⟨c.p0, Prod.ext c.coord_p0 hr.1⟩
  have h (i : K) : (Pi.single i (x i), 0) ∈ B • s := by
    have pos : (0 : ℤ) < c.N := by exact_mod_cast c.pos
    obtain ⟨k,e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) c.N).mp (congrFun hx i)
    have hb := hB i
    rw [e,mul_comm (B : ℤ),mul_le_mul_iff_of_pos_left pos,
      mul_nonneg_iff_of_pos_left pos] at hb
    refine Set.nsmul_subset_nsmul_right hs (show k.toNat ≤ B by omega) ?_
    have hi : (Pi.single i (c.N : ℤ), 0) ∈ s :=
      ⟨c.pt i, Prod.ext (c.coord_pt _) (hr.2 _)⟩
    rw [e, mul_comm]
    simpa only [Prod.smul_mk, smul_zero, ← Pi.single_nsmul, nsmul_eq_mul (α := ℤ),
      Int.toNat_of_nonneg hb.1] using (Set.nsmul_mem_nsmul (n := k.toNat) hi)
  rw [Nat.card_eq_fintype_card, mul_smul]
  rw [show (x, (0 : V)) = ∑ i, (Pi.single i (x i), 0) from
    Prod.ext (by simp [Prod.fst_sum, univ_sum_single]) (by simp [Prod.snd_sum])]
  simpa [s] using sum_mem (t := univ) (fun i _ => h i)

def masks (d R : ℕ) : ℕ := R + 2*d + 1

/-- Number of pins for a given degree and radius of the target region. -/
def pins (K : Type*) (d R : ℕ) : ℕ :=
  d + masks d R + Nat.card K * (3 * masks d R)

variable [Finite K] {R : ℕ}

def Pin (T : K → ℤ) (x : Fin n → A) : Prop := ∑ i, c.coord (x i) = T

omit [Finite K] [Module ℂ V] in
theorem graph_sum (r : A → V) (x : Fin n → A) :
    ∑ i, c.graph r (x i) = (∑ i, c.coord (x i), ∑ i, r (x i)) :=
  Prod.ext (by simp [Prod.fst_sum, graph]) (by simp [Prod.snd_sum, graph])

omit [Finite K] in
theorem bound_sum (x : Fin n → A) (i : K) :
    |(∑ j, c.coord (x j)) i| ≤ 2 * n * c.N := by
  rw [Finset.sum_apply]
  exact ((abs_sum_le_sum_abs ..).trans (sum_le_sum (fun _ _ => c.bound _ i))).trans_eq (by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring)

omit [Module ℂ V] in
/-- Masking puts a tuple on the pin slice, via a congruence condition on
the masks depending only on the original tuple. -/
theorem can_pin {r : A → V} (hr : c.Anchored r) (T : K → ℤ)
    (hT : ∀ i, |T i| ≤ R * c.N) (x : Fin d → A) :
    ∃ b, ∀ y : Fin (masks d R) → A,
      (∀ j i, c.coord (y j) i ≤ -(c.N : ℤ)) →
      ∑ j, c.reduction (c.coord (y j)) = b →
        ∃ z : Fin (pins K d R) → A, c.Pin T z ∧
          ∑ j, r (z j) = ∑ j, r (x j) + ∑ j, r (y j) := by
  let X := ∑ j, c.coord (x j)
  refine ⟨c.reduction (T-X), fun y hy he => ?_⟩
  let Y := ∑ j, c.coord (y j)
  have hpad := c.pad hr (T-X-Y) (by rw [map_sub, ← he, ← map_sum, sub_self])
    (3 * masks d R) (fun i => by
      simp only [Pi.sub_apply]
      have hx := abs_le.mp (c.bound_sum x i)
      have hy1 := (abs_le.mp (c.bound_sum y i)).1
      have hy2 : Y i ≤ masks d R * -(c.N : ℤ) := by
        unfold Y; rw [Finset.sum_apply]
        simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
          sum_le_sum (s := univ) (fun j _ => hy j i)
      change _ ≤ X i ∧ X i ≤ _ at hx
      change _ ≤ Y i at hy1
      have ht := abs_le.mp (hT i)
      simp only [masks, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hy1 hy2 ⊢
      constructor <;> linarith)
  have h := add_mem_sum (add_mem_sum (sum_mem_range (c.graph r) x)
    (sum_mem_range _ y)) hpad
  obtain ⟨z,hz⟩ := mem_range_sum h
  rw [graph_sum, graph_sum, graph_sum, Prod.mk_add_mk, Prod.mk_add_mk,
    show X + Y + (T-X-Y) = T by abel, add_zero] at hz
  exact ⟨z,Prod.mk.inj hz⟩

/-- Coercivity for average tests on the pin slice. -/
theorem coercivity (hp : DegreeLE d p) {r : A → V} (hr : c.Anchored r)
    (T : K → ℤ) (hT : ∀ i, |T i| ≤ R * c.N)
    (ν : Law (Fin n → A)) {B : ℝ}
    (h : ∀ x : Fin (pins K d R) → A, c.Pin T x →
      ‖ν.avg (fun y => p (∑ i, r (x i) + ∑ i, r (y i)))‖ ≤ B) :
    ∀ v ∈ (pins K d R + n) • Set.range r,
      ‖p v‖ ≤ DegreeLE.loss (pins K d R + n) d * B := by
  have : NeZero c.N := ⟨c.pos.ne'⟩
  choose lift el hl using c.negative_lift
  refine hp.mask (s := Set.range r) (m := masks d R) (by unfold masks; omega) ⟨c.p0,hr.1⟩
    (fun a => r (lift a)) (fun _ => Set.mem_range_self _)
    (k := n) (by unfold pins; omega) (ν.map (fun x => ∑ i, r (x i))) ?_ ?_
  · intro _ hx
    obtain ⟨x,-,rfl⟩ := Law.mem_supp_map.mp hx
    exact sum_mem_range ..
  intro _ hv
  obtain ⟨x,rfl⟩ := mem_range_sum hv
  obtain ⟨b,hb⟩ := c.can_pin hr T hT x
  refine ⟨b, fun y hy => ?_⟩
  obtain ⟨z,hz,e⟩ := hb (fun i => lift (y i)) (fun _ => hl _) (by simp [el,hy])
  rw [Law.avg_map, ← e]
  exact h _ hz

/-! ### Tests via pin sampling -/

/-- A set of tuples covers a pin slice, with small marginal error. First
choose a target pin total and a reference law for the suffix. Then any pinned
prefix having that total admits a law of suffixes which

* takes the tuple into our set, and
* matches the reference law on low-order marginals up to small error. -/
def Covers (R m n d : ℕ) (ε : ℝ) (s : Set (Fin (m+n) → A)) : Prop :=
  ∃ T : K → ℤ, (∀ i, |T i| ≤ R * c.N) ∧
    ∃ ν : Law (Fin n → A), ∀ x : Fin m → A, c.Pin T x →
      ∃ μ : Law (Fin n → A), MarginalClose d ε ν μ ∧
        ∀ y ∈ μ.supp, Fin.append x y ∈ s

variable {c} {ε : ℝ}

omit [Finite K] in
theorem Covers.mono {s t : Set (Fin (m+n) → A)} (h : c.Covers R m n d ε s)
    (hst : s ⊆ t) : c.Covers R m n d ε t := by
  obtain ⟨T,hT,ν,hν⟩ := h
  refine ⟨T,hT,ν, fun x hx => ?_⟩
  obtain ⟨μ,hμ,h⟩ := hν x hx
  exact ⟨μ,hμ,fun y hy => hst (h y hy)⟩

/-- Choose ε sufficiently small depending on sizes, before any cube is given. -/
def Tight (K : Type*) (d R n : ℕ) (ε : ℝ) : Prop :=
  DegreeLE.loss (pins K d R + n) d * ((3 : ℝ)^n + 1) * ε < 1

theorem exists_tight (K : Type*) (d R n : ℕ) : ∃ ε : ℝ, 0 < ε ∧ Tight K d R n ε :=
  exists_pos_mul_lt zero_lt_one _

/-- For ε chosen sufficiently small, bounds of size εB on tuples covering
a slice strictly improve any positive bound B on all tuples. -/
theorem Covers.improve (ht : Tight K d R n ε)
    (hp : DegreeLE d p) {r : A → V} (hr : c.Anchored r)
    {B : ℝ} (b : 0 < B)
    (hb : ∀ v ∈ (pins K d R + n) • Set.range r, ‖p v‖ ≤ B)
    (h : c.Covers R (pins K d R) n d ε {x | ‖p (∑ i, r (x i))‖ ≤ ε * B}) :
    ∀ v ∈ (pins K d R + n) • Set.range r, ‖p v‖ < B := by
  obtain ⟨T,hT,ν,hν⟩ := h
  intro v hv
  refine lt_of_le_of_lt ?_ (by simpa using mul_lt_mul_of_pos_right ht b)
  rw [mul_assoc, mul_assoc, add_mul, one_mul]
  refine c.coercivity hp hr T hT ν ?_ v hv
  intro x hx
  obtain ⟨μ,hμ,h⟩ := hν x hx
  let px (w : V) := p (∑ i, r (x i) + w)
  have e := hμ.avg_bound r ⟨c.p0,hr.1⟩ (p := px)
    (hp.pre (.add (.const _) .id)) (fun _ hw => hb _ (add_mem_sum (sum_mem_range _ x) hw))
  refine (norm_le_norm_sub_add ..).trans (add_le_add e (μ.norm_avg_le (fun y hy => ?_)))
  simpa [Fin.sum_univ_add, px] using h y hy

/-! ### Variation of parameters -/

end Cube

namespace DegreeLE

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- A set of permissible perturbations at x for normalized polynomials. -/
def window (d : ℕ) (g : ι → W) (s : Finset ι) (ε : ℝ) (x : W) : Set W :=
  {y | ∀ p : W → ℂ, DegreeLE d p →
    ∀ B : ℝ, 0 ≤ B → (∀ i ∈ s, ‖p (g i)‖ ≤ B) →
      ‖p x - p y‖ ≤ ε * B}

def Determining (d : ℕ) (g : ι → W) (s : Finset ι) : Prop :=
  ∀ p : W → ℂ, DegreeLE d p → (∀ i ∈ s, p (g i) = 0) → ∀ x, p x = 0

open Topology in
theorem determining_set {J : Type*} [Finite J] (d : ℕ)
    (g : ι → J → ℂ)
    (hg : AlgebraicIndependent ℂ (fun j x => g x j)) :
    ∃ s, Determining d g s ∧
      ∀ ε : ℝ, 0 < ε → ∀ x, window d g s ε x ∈ 𝓝 x :=
  norming_set d g hg

end DegreeLE

namespace Cube

open DegreeLE

variable [Finite K] {c : Cube K A} {R : ℕ} {ε : ℝ}
variable {W : Type*} [AddCommGroup W] [Module ℂ W]
variable {g : ι → W} {s : Finset ι} {P : V × W → ℂ}

/-- If, for each test parameter, we have vanishing with slightly perturbed
parameter on tuples covering some pin slice, then we have full vanishing. -/
theorem residual_zero [Finite A] (hs : Determining d g s) (ht : Tight K d R n ε)
    (hp : DegreeLE d P) {r : A → V} (hr : c.Anchored r)
    (h : ∀ i ∈ s, c.Covers R (pins K d R) n d ε
      {x | ∃ w ∈ window d g s ε (g i), P (∑ j, r (x j), w) = 0}) :
    ∀ (x : Fin (pins K d R + n) → A) (w : W), P (∑ j, r (x j), w) = 0 := by
  have deg v : DegreeLE d (fun w => P (v,w)) := hp.pre (.prodMk (.const _) .id)
  intro x
  refine hs _ (deg _) (fun i₀ hi₀ => ?_)
  have : Nonempty s := ⟨⟨i₀,hi₀⟩⟩
  have : Nonempty A := ⟨c.p0⟩
  obtain ⟨⟨x',i⟩,hb⟩ := Finite.exists_max (fun t : (Fin (pins K d R + n) → A) × s =>
    ‖P (∑ j, r (t.1 j), g t.2.val)‖)
  let B := ‖P (∑ j, r (x' j), g i.val)‖
  suffices b : B ≤ 0 from norm_le_zero_iff.mp ((hb (x, ⟨i₀,hi₀⟩)).trans b)
  by_contra! b
  apply lt_irrefl B
  refine Covers.improve ht (p := fun v => P (v, g i.val)) (hp.pre (.prodMk .id (.const _)))
    hr b ?_ ((h _ i.prop).mono ?_) _ (sum_mem_range r x')
  · intro v hv
    obtain ⟨y,rfl⟩ := mem_range_sum hv
    exact hb (y,i)
  · rintro y ⟨w,hw,e⟩
    have hz := hw _ (deg (∑ j, r (y j))) B b.le (fun k hk => hb (y,⟨k,hk⟩))
    rwa [e, sub_zero] at hz

/-! ### Splitting off an affine background -/

/-- Real coordinates scaled back to [-2, 2]. -/
def posn (c : Cube K A) (a : A) (i : K) : ℝ := c.coord a i / (c.N : ℝ)

/-- Sum of scaled coordinates, viewed in ℂ. -/
def total (c : Cube K A) (x : Fin n → A) : K → ℂ :=
  fun i => ((∑ j, c.posn (x j)) i : ℝ)

/-- The vanishing theorem for labels not assumed anchored. Real costs stored
in our grid are read off linearly from parameters (via `hor`). -/
theorem label_zero [Finite A] (hs : Determining d g s) (ht : Tight K d R n ε)
    (hp : DegreeLE d P) (f : A → V)
    {hor : W → K → ℂ} (dhor : DegreeLE 1 hor)
    (h : ∀ i ∈ s, c.Covers R (pins K d R) n d ε
      {x | ∃ w ∈ window d g s ε (g i), hor w = c.total x ∧
        P (∑ j, f (x j), w) = 0}) :
    ∀ (x : Fin (pins K d R + n) → A) (w : W), hor w = c.total x →
      P (∑ j, f (x j), w) = 0 := by
  classical
  let b := f c.p0
  let L := (Pi.basisFun ℂ K).constr ℂ (fun i => f (c.pt i) - b)
  let z (a : A) (i : K) : ℂ := c.posn a i
  let r a := f a - b - L (z a)
  have hr : c.Anchored r := by
    constructor
    · have e : z c.p0 = 0 := by ext; simp [z, posn, coord_p0]
      simp [r, b, e]
    · intro i
      have e : z (c.pt i) = Pi.basisFun ℂ K i := by
        ext j
        have : (c.N : ℂ) ≠ 0 := by exact_mod_cast c.pos.ne'
        by_cases he : j = i <;> simp [he, z, posn, coord_pt, this]
      unfold r L
      rw [e, Module.Basis.constr_basis, sub_self]
  let k := pins K d R + n
  let Q (t : V × W) := P (t.1 + L (hor t.2) + k • b, t.2)
  have dq : DegreeLE d Q :=
    hp.pre (.prodMk (.add (.add .fst ((dhor.post L).pre .snd)) (.const _)) .snd)
  have eqn (x : Fin k → A) (w) (e : hor w = c.total x) :
      Q (∑ j, r (x j), w) = P (∑ j, f (x j), w) := by
    have ee : hor w = ∑ j, z (x j) := by
      rw [e]
      ext
      simp [z,total]
    simp only [Q,r,ee,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      map_sum,sub_add_cancel]
  intro x w hw
  rw [← eqn x w hw]
  refine residual_zero hs ht dq hr (fun i hi => (h i hi).mono ?_) x w
  rintro y ⟨w',h',e,hp'⟩
  exact ⟨w',h',(eqn y w' e).trans hp'⟩

end Cube

/-! ### Criterion for marginal control

For application, we will obtain sampling by starting with iid columns, and
conditioning on incidence (an event depending on the pin). To verify the
required closeness, it suffices to compare total incidence weights when we
pin an additional d columns.
-/

namespace MarginalClose

def Sym (w : (Fin n → A) → ℝ) : Prop :=
  ∀ (e : Equiv.Perm (Fin n)) x, w (x ∘ e) = w x

private theorem avg_weighted_le (ρ : Law A) {w : (Fin (d+n) → A) → ℝ}
    (sym : Sym w) {D : ℝ}
    (h : ∀ x ∈ (ρ.iid d).supp, |(ρ.iid n).avg (fun y => w (Fin.append x y))| ≤ D)
    {t : Finset (Fin (d+n))} (ht : #t ≤ d)
    {f : (Fin (d+n) → A) → ℂ} (hf : DependsOn f t)
    {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) :
    ‖(ρ.iid (d+n)).avg (fun x => w x • f x)‖ ≤ D * B := by
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (α := ↥t) (β := Fin d) (by simpa)
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair
    _ _ Subtype.val_injective ((Fin.castAdd_injective d n).comp i.injective)
  have hρ : (ρ.iid (d+n)).map (fun x => x ∘ e) = ρ.iid (d+n) :=
    Law.pi_reindex (fun _ => ρ) e.injective
  rw [← hρ, Law.avg_map, Law.avg_iid_add]
  refine Law.norm_avg_le _ fun x hx => ?_
  obtain ⟨z,_⟩ := (ρ.iid n).nonempty
  have e' (y) : f (Fin.append x y ∘ e) = f (Fin.append x z ∘ e) := by
    refine hf (fun j hj => ?_)
    have hj' : e j = Fin.castAdd n (i ⟨j,hj⟩) := he ⟨j,hj⟩
    simp [hj']
  rw [Law.avg_congr (g := fun y => w (Fin.append x y) • f (Fin.append x z ∘ e))
      (fun y _ => by rw [sym, e' y]),
    Law.avg_smul_const, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (h x hx) (hb _) (norm_nonneg _) ((abs_nonneg _).trans (h x hx))

theorem of_tilt (ρ : Law A) {w u : (Fin (d+n) → A) → ℝ}
    (sw : Sym w) (su : Sym u) {ε : ℝ}
    (h : ∀ x ∈ (ρ.iid d).supp,
      |(ρ.iid n).avg (fun y => w (Fin.append x y)) -
        (ρ.iid n).avg (fun y => u (Fin.append x y))| ≤
          ε / 2 * (ρ.iid (d+n)).avg w)
    {nw nu pw pu} :
    MarginalClose d ε ((ρ.iid (d+n)).tilt w nw pw) ((ρ.iid (d+n)).tilt u nu pu) := by
  intro t ht f hf B _ hb
  let σ := ρ.iid (d+n)
  let μ := σ.tilt w nw pw
  let ν := σ.tilt u nu pu
  let g x := f x - ν.avg f
  have hg x : ‖g x‖ ≤ B + B :=
    (norm_sub_le ..).trans (add_le_add (hb x) (ν.norm_avg_le fun _ _ => hb _))
  have h0 : ν.avg g = 0 := by unfold g; rw [Law.avg_sub, Law.avg_const, sub_self]
  have e : σ.avg w • (μ.avg f - ν.avg f) =
      σ.avg (fun x => (w x - u x) • g x) := by
    simp only [sub_smul, Law.avg_sub]
    rw [← σ.smul_avg_tilt w nw pw, ← σ.smul_avg_tilt u nu pu,
      h0, smul_zero, sub_zero]
    unfold g; rw [Law.avg_sub, Law.avg_const]
  apply (mul_le_mul_iff_right₀ pw).mp
  rw [← Real.norm_of_nonneg pw.le, ← norm_smul, e, Real.norm_of_nonneg pw.le]
  refine le_trans (avg_weighted_le ρ (D := ε / 2 * σ.avg w)
    (w := fun x => w x - u x) ?_ ?_ ht ?_ hg) ?_
  · intro e x; dsimp only; rw [sw, su]
  · intro x hx; rw [Law.avg_sub]; exact h x hx
  · intro x y he; unfold g; rw [hf he]
  · unfold σ; exact le_of_eq (by ring)

end MarginalClose

namespace Cube

variable (c : Cube K A)

/-- Coverage criterion from counts after pinning d additional slots. -/
theorem covers_of_tilt (ρ : Law A)
    {ε : ℝ} {R : ℕ} (T : K → ℤ) (hT : ∀ i, |T i| ≤ R * c.N)
    (w : (Fin m → A) → (Fin (d+n) → A) → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (sw : ∀ x, MarginalClose.Sym (w x))
    (pw : ∀ x, c.Pin T x → 0 < (ρ.iid (d+n)).avg (w x))
    (h : ∀ x, c.Pin T x → ∀ x', c.Pin T x' →
      ∀ z : Fin d → A, (∀ i, z i ∈ ρ.supp) →
      |(ρ.iid n).avg (fun y => w x (Fin.append z y)) -
        (ρ.iid n).avg (fun y => w x' (Fin.append z y))| ≤
          ε / 2 * (ρ.iid (d+n)).avg (w x))
    {s : Set (Fin (m+(d+n)) → A)}
    (hs : ∀ x, c.Pin T x → ∀ y, (∀ i, y i ∈ ρ.supp) →
      w x y ≠ 0 → Fin.append x y ∈ s) :
    c.Covers R m (d+n) d ε s := by
  refine ⟨T, hT, ?_⟩
  by_cases he : ∃ x : Fin m → A, c.Pin T x
  · obtain ⟨x,hx⟩ := he
    let ν y (hy : c.Pin T y) :=
      (ρ.iid (d+n)).tilt (w y) (fun _ _ => hw ..) (pw y hy)
    refine ⟨ν x hx, fun y hy => ⟨ν y hy, ?_, ?_⟩⟩
    · exact .of_tilt ρ (sw _) (sw _) (fun z hz => h x hx y hy z (Law.mem_supp_iid.mp hz))
    · intro z hz
      simp only [ν, Law.mem_supp_tilt, Law.mem_supp_iid] at hz
      exact hs y hy z hz.1 hz.2
  · exact ⟨ρ.iid _,fun x hx => (he ⟨x,hx⟩).elim⟩

end Cube

end OAI.NumberTheory.Transcendence.MixedTate.Interpolation
