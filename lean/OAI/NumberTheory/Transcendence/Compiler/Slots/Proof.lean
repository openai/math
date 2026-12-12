module

public import OAI.NumberTheory.Transcendence.Compiler.Slots.Numeric
import OAI.NumberTheory.Transcendence.Compiler.Slots.Packing
import OAI.NumberTheory.Transcendence.MatrixApprox.Tensor

/-!
# Slots in parallel

Tensor slots and apply the aggregate rules, proving the slot
compiler theorem (from the base compiler theorem). The rank/precision
argument works over arbitrary normed fields; in particular it will work
at finite places too.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open MatrixApprox
open MumfordTate.L (layout)
open Fintype (card)

/-! ## Parallel warps and estimates -/

variable {S : Type} [Fintype S]

section

variable {F : Type} {A C A' C' M M' : S → Type}

theorem parallel_warp [CommSemiring F] [DecidableEq S]
    [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]
    (L : ∀ i, Matrix (C' i) (C i) F) (R : ∀ i, Matrix (A i) (A' i) F)
    (U : ∀ i, Matrix (C i × M' i) (A i × M i) F) :
    parallel (fun i => warp (L i) (R i) (U i)) =
      warp (piKronecker L) (piKronecker R) (parallel U) :=
  eq_of_cut_eq (by simp only [cut_parallel, cut_warp, piKronecker_mul, implies_true])

namespace Slots

variable [NormedField F] [DecidableEq S]
  [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]
  [∀ i, Fintype (A' i)] [∀ i, Fintype (C' i)]
  [∀ i, Fintype (M i)] [∀ i, Fintype (M' i)]

theorem CloseFrom.parallel
    {T : ∀ i, Matrix (C i × M' i) (A i × M i) F}
    {U : ∀ i, Matrix (C' i × M' i) (A' i × M i) F}
    {r : S → ℝ} {v P : ℝ}
    (hv : 0 ≤ v) (hP : 0 ≤ P)
    (cl : ∀ i, CloseFrom (r i) (-(P + card S * (v+2))) (T i) (U i))
    (small : ∀ i, MatSmall v (T i)) :
    CloseFrom (∑ i, r i * ∏ j ∈ Finset.univ.erase i, (card (A j × M j) : ℝ))
      (-P) (parallel T) (parallel U) := by
  choose L R ne using cl
  refine ⟨piKronecker L, piKronecker R, ?_⟩
  rw [← parallel_warp L R U]
  exact (piKronecker_near hv hP ne small).submatrix _ _

namespace Scale.Valid

variable {X : Type} [Fintype X] [DecidableEq X] {p : Scale} {b h : ℕ}
  {T : X → ∀ i, Matrix (C i × M' i) (A i × M i) F}
  {U : X → ∀ i, Matrix (C' i × M' i) (A' i × M i) F}
  {z : S → ℝ} {v P ρ : ℝ}

theorem mount_close_scaled (hp : p.Valid b h (card S))
    (hv : 0 ≤ v) (hP : 0 ≤ P) (hρ : 0 ≤ ρ) (hz : ∀ i, 0 ≤ z i)
    (sectors : (card X : ℝ) * (∏ i, z i) ≤ p.cap b (card S))
    (input : ∀ i, p.Input b h (z i) (A i) (M i))
    (small : ∀ x i, MatSmall v (T x i))
    (cl : ∀ x i, CloseFrom (ρ * p.rank b h (z i)) (-p.prec v P) (T x i) (U x i)) :
    CloseFrom (ρ * p.fee b h (card S)) (-P) (mount T) (mount U) := by
  have near (x : X) := CloseFrom.parallel hv hP (fun i =>
    (cl x i).mono le_rfl (neg_le_neg (hp.prec_ge hv))) (small x)
  exact (CloseFrom.stack near).mono (hp.rank_tensor (by positivity)
    hρ hz (by intros; positivity) sectors input) le_rfl

theorem mount_close (hp : p.Valid b h (card S))
    (hv : 0 ≤ v) (hP : 0 ≤ P) (hz : ∀ i, 0 ≤ z i)
    (sectors : (card X : ℝ) * (∏ i, z i) ≤ p.cap b (card S))
    (input : ∀ i, p.Input b h (z i) (A i) (M i))
    (small : ∀ x i, MatSmall v (T x i))
    (cl : ∀ x i, CloseFrom (p.rank b h (z i)) (-p.prec v P) (T x i) (U x i)) :
    CloseFrom (p.fee b h (card S)) (-P) (mount T) (mount U) := by
  simpa only [one_mul] using hp.mount_close_scaled (U := U) hv hP
    zero_le_one hz sectors input small (by simpa only [one_mul])

end Scale.Valid
end Slots
end

/-! ## Monomial tuples -/

section
variable {B D : Type}

/-- Combine exponent tuples on disjoint variable sets. -/
def splice [Finite D] (e : B × S ≃ D) (a : S → B →₀ ℕ) : D →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun d => a (e.symm d).2 (e.symm d).1)

variable [Fintype B] [Fintype D] (e : B × S ≃ D) (a : S → B →₀ ℕ)

omit [Fintype B] [Fintype S] in
theorem splice_apply (b : B) (i : S) : splice e a (e (b,i)) = a i b := by
  simp [splice]

private theorem degree_fin (m : D →₀ ℕ) : Finsupp.degree m = ∑ d, m d :=
  Finsupp.sum_fintype m (fun _ x => x) (by simp)

theorem degree_splice : Finsupp.degree (splice e a) = ∑ i, Finsupp.degree (a i) := by
  rw [degree_fin, ← e.sum_comp, Fintype.sum_prod_type_right]
  simp only [splice_apply, degree_fin]

theorem powMon_fin {R : Type} [CommMonoid R] (m : D →₀ ℕ) (x : D → R) :
    powMon m x = ∏ d, x d ^ m d :=
  Finsupp.prod_fintype m _ (fun _ => pow_zero _)

theorem powMon_splice {R : Type} [CommMonoid R] (x : D → R) :
    powMon (splice e a) x = ∏ i, powMon (a i) (fun b => x (e (b,i))) := by
  rw [powMon_fin, ← e.prod_comp, Fintype.prod_prod_type_right]
  simp only [splice_apply, powMon_fin]

omit [Fintype S] in
theorem splice_surjective : Function.Surjective (splice e) := by
  intro m
  refine ⟨fun i => Finsupp.equivFunOnFinite.symm (fun b => m (e (b,i))), ?_⟩
  ext d
  obtain ⟨⟨b,i⟩,rfl⟩ := e.surjective d
  simp [splice_apply]

variable {Y : Type} {b : Y → B →₀ ℕ} {n : ℕ}

theorem Spans.splice (h : Spans n b) :
    Spans n (fun y : S → Y => splice e (b ∘ y)) := by
  intro m hm
  obtain ⟨a,rfl⟩ := splice_surjective e m
  rw [degree_splice] at hm
  have ha (i : S) : Finsupp.degree (a i) ≤ n :=
    (Finset.single_le_sum (by intros; exact Nat.zero_le _) (Finset.mem_univ i)).trans hm
  choose y hy using fun i => h (a i) (ha i)
  exact ⟨y, congrArg (Compiler.splice e) (show b ∘ y = a by ext i : 1; exact hy i)⟩

theorem BoundedDeg.splice (h : BoundedDeg n b) :
    BoundedDeg (card S * n) (fun y : S → Y => splice e (b ∘ y)) := by
  intro y
  rw [degree_splice]
  exact (Finset.sum_le_sum (fun i _ => h (y i))).trans (by simp)

end

/-! ## Sectors in parallel -/

variable {B H Y M Y' M' : Type} {Z : S → Type}

section
variable {R : Type}

/-- Evaluation of bundled coordinates at one slot. -/
def atSlot (u : (S → Y) × (S → M)) (i : S) : Y × M := (u.1 i, u.2 i)

/-- Sector kernels in parallel, with all three index sets
(sector, polynomial state, memory) bundled slotwise. -/
def parallelSector [CommMonoid R]
    (U : ∀ i, Matrix (Z i × Y' × M') (Z i × Y × M) R) :
    Matrix ((∀ i, Z i) × (S → Y') × (S → M'))
      ((∀ i, Z i) × (S → Y) × (S → M)) R :=
  Matrix.of fun c a =>
    ∏ i, U i (c.1 i, atSlot c.2 i) (a.1 i, atSlot a.2 i)

theorem parallelSector_apply [CommMonoid R]
    (U : ∀ i, Matrix (Z i × Y' × M') (Z i × Y × M) R) (c a) :
    parallelSector U c a = ∏ i, U i (c.1 i, atSlot c.2 i) (a.1 i, atSlot a.2 i) := rfl

theorem prod_sum_atSlot [CommSemiring R] [DecidableEq S] [Fintype Y] [Fintype M]
    (f : S → Y × M → R) :
    ∏ i, ∑ j, f i j = ∑ u : (S → Y) × (S → M), ∏ i, f i (atSlot u i) := by
  rw [Fintype.prod_sum]
  exact ((Equiv.arrowProdEquivProdArrow ..).symm.sum_comp _).symm

theorem Plays.parallelSector [CommSemiring R] [DecidableEq S] [Fintype Y'] [Fintype M']
    {U : ∀ i, Matrix (Z i × Y' × M') (Z i × Y × M) R}
    {q r : ∀ i, Z i} {x : S → Y' × M' → R} {y : S → Y × M → R}
    (h : ∀ i, Plays (U i) (q i) (x i) (r i) (y i)) :
    Plays (parallelSector U) q (fun u => ∏ i, x i (atSlot u i))
      r (fun u => ∏ i, y i (atSlot u i)) := by
  classical
  intro z u
  simp only [parallelSector_apply, ← Finset.prod_mul_distrib]
  rw [← prod_sum_atSlot (fun i j => x i j * U i (q i,j) (z i,atSlot u i))]
  simp only [(h _).coeff, Fintype.prod_ite_zero]
  split_ifs <;> grind

variable {X : Type} [DecidableEq X] [CommMonoidWithZero R]

def mountSector (U : X → ∀ i, Matrix (Z i × Y' × M') (Z i × Y × M) R) :=
  stack (fun x => parallelSector (U x))

variable (U : X → ∀ i, Matrix (Z i × Y' × M') (Z i × Y × M) R)

def mountLayoutEquiv (X : Type) (Z : S → Type) (Y : Type) :
    (X × (∀ i, Z i)) × (S → Y) ≃ X × (∀ i, Z i × Y) :=
  (Equiv.prodAssoc ..).trans
    (Equiv.prodCongr (Equiv.refl X) (Equiv.arrowProdEquivProdArrow ..).symm)

theorem layout_mountSector :
    layout (mountSector U) = (mount (fun x i => layout (U x i))).submatrix
      (Prod.map (mountLayoutEquiv ..) id) (Prod.map (mountLayoutEquiv ..) id) := by
  ext
  simp only [MumfordTate.L.layout, mountSector, Matrix.submatrix_apply, stack_apply, mount_apply,
    parallelSector_apply]
  rfl

theorem mount_layout :
    mount (fun x i => layout (U x i)) = (layout (mountSector U)).submatrix
      (Prod.map (mountLayoutEquiv ..).symm id) (Prod.map (mountLayoutEquiv ..).symm id) := by
  rw [layout_mountSector]
  rfl

end

/-! ## Kernels -/

section

variable [DecidableEq S]

def Kernel.inParallel (K : S → Kernel B (Y' × M') (Y × M)) :
    Kernel (B × S) ((S → Y') × (S → M')) ((S → Y) × (S → M)) where
  Tag := ∀ i, (K i).Tag
  ker t := Matrix.of fun v u =>
    ∏ i, MvPolynomial.rename (fun b => (b,i)) ((K i).ker (t i) (atSlot v i) (atSlot u i))

theorem Kernel.size_inParallel (K : S → Kernel B (Y' × M') (Y × M)) :
    (inParallel K).size = ∏ i, (K i).size := Fintype.card_pi

variable {K : S → Kernel B (Y' × M') (Y × M)}

theorem Kernel.inParallel_lowDeg {d : S → ℕ} (h : ∀ i, (K i).LowDeg (d i)) :
    (inParallel K).LowDeg (∑ i, d i) := by
  intro t v u
  simp only [inParallel, Matrix.of_apply]
  exact (MvPolynomial.totalDegree_finsetProd ..).trans (Finset.sum_le_sum
    (fun i _ => (MvPolynomial.totalDegree_rename_le ..).trans (h i _ _ _)))

theorem Expands.parallelSector
    {U : ∀ i, Matrix (Z i × Y' × M') (Z i × Y × M) ℂ}
    {w : ∀ i, Z i → B → ℂ} (h : ∀ i, Expands (w i) (K i) (U i)) :
    Expands (fun z bs => w bs.2 (z bs.2) bs.1) (Kernel.inParallel K)
      (parallelSector U) := by
  choose a r e using h
  refine ⟨fun t => piKronecker (fun i => a i (t i)), ?_, ?_⟩
  · intro t y z n
    ext ⟨b,i⟩ : 1
    exact congrFun (r i (t i) (y i) (z i) (Finset.prod_ne_zero_iff.mp n i (Finset.mem_univ _))) b
  · intro y z v u
    simp only [parallelSector_apply, e, Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [Finset.prod_mul_distrib, piKronecker_apply, Kernel.inParallel, Matrix.of_apply,
      map_prod, MvPolynomial.eval_rename]
    rfl

end

/-! ## Read actions -/

section

variable [Fintype B] [Fintype H]

private theorem ev₂_splice (y : Y → H →₀ ℕ) (m : M → B ⊕ H →₀ ℕ)
    (v : H × S → ℂ) (x : B × S → ℂ) (t : H × S → ℂ) :
    ev₂ (fun a => splice (.refl _) (y ∘ a))
      (fun a => splice (Equiv.sumProdDistrib ..) (m ∘ a)) v (Sum.elim x t) =
      fun u => ∏ i, ev₂ y m (fun b => v (b,i))
        (Sum.elim (fun b => x (b,i)) (fun b => t (b,i))) (atSlot u i) := by
  funext u
  simp only [ev₂, powMon_splice, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have e : (fun b => Sum.elim x t (Equiv.sumProdDistrib _ _ _ (b,i))) =
      Sum.elim (fun b => x (b,i)) (fun b => t (b,i)) := by
    funext b
    cases b <;> rfl
  rw [e]
  rfl

theorem Reads.parallelSector [DecidableEq S] [Fintype Y'] [Fintype M']
    {U : ∀ i, Matrix (Z i × Y' × M') (Z i × Y × M) ℂ}
    {y' : Y' → H →₀ ℕ} {m' : M' → B ⊕ H →₀ ℕ}
    {y : Y → H →₀ ℕ} {m : M → B ⊕ H →₀ ℕ}
    {z : ∀ i, Z i} {w : B × S → ℂ}
    (h : ∀ i, Reads (U i) y' m' y m (z i) (fun b => w (b,i))) :
    Reads (parallelSector U)
      (fun a => splice (.refl _) (y' ∘ a))
      (fun a => splice (Equiv.sumProdDistrib ..) (m' ∘ a))
      (fun a => splice (.refl _) (y ∘ a))
      (fun a => splice (Equiv.sumProdDistrib ..) (m ∘ a))
      z w := by
  intro v x t
  rw [ev₂_splice, ev₂_splice]
  exact Plays.parallelSector (fun i =>
    h i (fun b => v (b,i)) (fun b => x (b,i)) (fun b => t (b,i)))

end

namespace Slots.Scale

/-! ## Bulk widths -/

variable {p : Scale} {b h : ℕ}

private theorem power_width [DecidableEq S] [Fintype Y] {n : ℕ}
    (le : (card Y : ℝ) ≤ p.a * (p.k : ℝ)^n) :
    (card (S → Y) : ℝ) ≤ (p.bulk (card S)).a * (p.k : ℝ)^(n*card S) := by
  rw [Fintype.card_fun, Nat.cast_pow, bulk_a, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) le _

section
variable [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']

theorem Fits.inParallel [Fintype B] [Fintype H] [DecidableEq S]
    (f : p.Fits (card B) (card H) Y M Y' M') :
    (p.bulk (card S)).Fits (card (B × S)) (card (H × S))
      (S → Y) (S → M) (S → Y') (S → M') := by
  rw [Fintype.card_prod, Fintype.card_prod]
  exact ⟨power_width f.state, power_width f.state',
    by rw [← add_mul]; exact power_width f.mem,
    by rw [← add_mul]; exact power_width f.mem'⟩

theorem Fits.input (f : p.Fits b h Y M Y' M') (I : Type) [Fintype I] :
    p.Input b h (card I) (I × Y) M := by
  rw [Input, Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_assoc]
  calc
    _ ≤ card I * ((p.a * (p.k : ℝ)^h) * (p.a * (p.k : ℝ)^(b+h))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul f.state f.mem (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans f.state))
        (Nat.cast_nonneg _)
    _ = _ := by
      rw [mass, show b+2*h = h+(b+h) by omega, pow_add _ h, sq]
      ac_rfl

end

private theorem Valid.degree_sum (v : p.Valid b h (card S)) {d : S → ℕ}
    (le : ∀ i, (d i : ℝ) ≤ p.a * p.k) :
    ((∑ i, d i : ℕ) : ℝ) ≤ (p.bulk (card S)).a * p.k := by
  rw [Nat.cast_sum, bulk_a]
  refine (Finset.sum_le_sum (fun i _ => le i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right v.slot_overhead (Nat.cast_nonneg _)

def Chart.inParallel [Fintype B] [Fintype H] (e : p.Chart B H Y M Y' M')
    (v : p.Valid (card B) (card H) (card S)) :
    (p.bulk (card S)).Chart (B × S) (H × S)
      (S → Y) (S → M) (S → Y') (S → M') where
  y a := splice (.refl _) (e.y ∘ a)
  x a := splice (Equiv.sumProdDistrib ..) (e.x ∘ a)
  y' a := splice (.refl _) (e.y' ∘ a)
  x' a := splice (Equiv.sumProdDistrib ..) (e.x' ∘ a)
  state := e.state.splice _
  memory := e.memory.splice _
  degree := by
    obtain ⟨d,le,y,m⟩ := e.degree
    exact ⟨card S * d, by simpa using! v.degree_sum (fun _ => le), y.splice _, m.splice _⟩

section
variable [DecidableEq S]
  {K : S → Kernel B (Y' × M') (Y × M)}

theorem Valid.parallel_degree (v : p.Valid b h (card S)) (cheap : ∀ i, p.Cheap (K i)) :
    ∃ d : ℕ, (d : ℝ) ≤ (p.bulk (card S)).a * p.k ∧ (Kernel.inParallel K).LowDeg d := by
  choose d le low using fun i => (cheap i).degree
  exact ⟨_, v.degree_sum le, Kernel.inParallel_lowDeg low⟩

theorem Valid.parallel_alpha (v : p.Valid b h (card S)) (cheap : ∀ i, p.Cheap (K i)) :
    ∃ q : ℝ, ((Kernel.inParallel K).size : ℝ) ≤ Real.exp (card S*q) ∧
      0 ≤ q ∧ q^8 ≤ Real.log p.k := by
  choose q size pos cost using fun i => (cheap i).alphabet
  have : Nonempty S := Fintype.card_pos_iff.mp v.slot_pos
  obtain ⟨i,-,max⟩ := Finset.exists_max_image Finset.univ q Finset.univ_nonempty
  refine ⟨q i, ?_, pos i, cost i⟩
  rw [Kernel.size_inParallel, Nat.cast_prod, Real.exp_nat_mul]
  exact (Finset.prod_le_prod₀ (by intros; positivity)
    (fun j hj => (size j).trans (Real.exp_le_exp.mpr (max j hj)))).trans (by simp)

end

/-! ## Slot compiler -/

private theorem sectors_bulk {X : Type} [Fintype X] [DecidableEq S]
    [∀ i, Fintype (Z i)] {c : ℝ}
    (h : card X * (∏ i, (card (Z i) : ℝ)) ≤ c) :
    (card (X × (∀ i, Z i)) : ℝ) ≤ c := by
  rwa [Fintype.card_prod, Fintype.card_pi, Nat.cast_mul, Nat.cast_prod]

theorem Valid.multi [Principle] [Fintype B] [Fintype H] [DecidableEq S]
    (v : p.Valid (card B) (card H) (card S)) :
    ∃ g, Multi p B H S g := by
  obtain ⟨g,agg⟩ := v.aggregate (Fintype.card_prod B S) (Fintype.card_prod H S)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro X Y M Y' M' Z A C _ _ _ _ _ _ _ _ _ T e pick fits sectors ready rich
    choose U cl small reads using fun x i => ready_iff.mp (ready x i)
    refine agg.good (U := mountSector U) (e.inParallel v) fits.inParallel
      (sectors_bulk sectors) ?_ ?_ rich
    · have cl' := v.mount_close (mul_pos v.a_pos v.m_pos).le v.threshold_pos.le
        (fun _ => Nat.cast_nonneg _) sectors (fun i => fits.input (Z i)) small
        (fun x i => (cl x i).mono le_rfl (neg_le_neg v.prec_target))
      rw [layout_mountSector]
      exact cl'.submatrix _ _
    · rintro ⟨x,z⟩ w h
      exact Reads.stack (Reads.parallelSector (fun i => reads x i (z i) _ (h i)))
  · intro X Y M Y' M' Z A C _ _ _ _ _ _ _ _ _ T t P K w
      ht hP fits sectors input cheap ends small thin
    choose U expands cl using fun x i => ends_iff.mp (ends x i)
    refine agg.terminal (U := mountSector U) fits.inParallel (sectors_bulk sectors)
      (v.parallel_degree cheap) (v.parallel_alpha cheap) ?_ ?_ thin
    · exact (v.mount_close ht hP (fun _ => Nat.cast_nonneg _) sectors input small cl)
        |>.trans_submatrix (mount_layout U)
    · exact Expands.stack (fun x => Expands.parallelSector (expands x))
  · intro F _ _ X M M' A C A' C' _ _ _ _ _ _ _ _ T U z t P ρ s r r'
      ht hP hρ hz sectors input small localStep cost loss
    exact (v.mount_close_scaled ht hP hρ hz sectors input small localStep).falters cost loss

end Slots.Scale

namespace Slots

theorem PackingPrinciple.assemblyStep [Principle] : PackingPrinciple where
  single _ _ _ _ _ v := v.single
  multi _ _ _ _ _ _ _ _ v := v.multi

end Slots

end OAI.NumberTheory.Transcendence.Compiler
