module

public import OAI.NumberTheory.Transcendence.Deep.RZ.Plane
import Mathlib.LinearAlgebra.Vandermonde
/-!
# A deformation-of-incidence argument on a curve

An elementary step of our zero-cycle argument, designed to use only *simple*
intersections. Write `n ≥ 1` for a modulus invertible in the base field.

Suppose a point-function `δ` on the curve (values in an `n`-torsion group)
has sum zero on each near-base cut as in `Plane`. We want to show that `δ`
is locally constant: the value at a point specializing to a good base-field
point agrees with the value there.

Use an `(n+1)`-by-`(n+1)` incidence matrix of ones off the diagonal and zeros
on the diagonal. This is singular mod `n` (columns sum to `n`) but nonsingular in
the field. Arrange one divisor for each row: it contains a distinguished fiber
and all the columns (blocks of fibers) incident with that row.
The key lemma `deform` says we can perturb the points over the distinguished
fiber arbitrarily along the curve and then perturb the cuts and remaining
points so as to preserve incidence. This immediately gives the desired
constancy by summing row relations.

The deformation lemma itself is proved via Hensel's lemma;
the requisite tangent-space condition reduces, via a polynomial degree count,
to invertibility of the incidence matrix.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.RZ.Plane.Incidence

open Polynomial
open scoped DualNumber

variable {k : Type} [Field k]
variable {R S : Type} [CommRing R] [CommRing S]
variable (F : Plane k) (n : ℕ)

abbrev Lines := Fin (n+1)

abbrev Shared := Lines n × Fin F.gap

abbrev All := Option (Shared F n)

abbrev Config := F.Batch (All F n)

/-- Number of fibers per row. -/
def size := n * F.gap + 1

/-- Width for perturbing each cut. -/
def width := size F n - F.gap

lemma width_add_gap (hn : n ≠ 0) : width F n + F.gap = size F n :=
  Nat.sub_add_cancel <| by
    unfold size
    have := Nat.mul_le_mul_right F.gap (Nat.one_le_iff_ne_zero.mpr hn)
    omega

variable {n}

abbrev InRow (i : Lines n) := Option ({j // j ≠ i} × Fin F.gap)

lemma lines_ne_card (i : Lines n) : Fintype.card {j // j ≠ i} = n := by
  rw [Fintype.card_subtype_compl (· = i)]
  simp [Lines]

lemma card_inRow (i : Lines n) : Fintype.card (InRow F i) = size F n := by
  simp only [InRow, Fintype.card_option, Fintype.card_prod, lines_ne_card, Fintype.card_fin, size]

variable {F}

def fromRow {i : Lines n} : InRow F i → All F n
  | none => none
  | some (j,l) => some (j,l)

variable (c : Config F n)

def row (i : Lines n) : F.Batch (InRow F i) where
  fiber j := c.fiber (fromRow j)
  inj := c.inj.comp (by rintro (_|⟨⟨_,_⟩,_⟩) (_|⟨⟨_,_⟩,_⟩) <;> simp [fromRow])

def block (i : Lines n) : F.Batch (Fin F.gap) where
  fiber l := c.fiber (some (i,l))
  inj := c.inj.comp (by intro; simp)

lemma prodPoly_eq (i : Lines n) :
    c.prodPoly = (block c i).prodPoly * (row c i).prodPoly := by
  unfold Batch.prodPoly
  conv_lhs =>
    rw [Fintype.prod_option, Fintype.prod_prod_type]
    rhs
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  conv_rhs => rhs; rw [Fintype.prod_option, Fintype.prod_prod_type]
  exact mul_left_comm _ _ _

/-! ### The tangent calculation

First a one-variable degree argument capturing the combinatorics.
-/

private lemma incidence_zero (hn : (n : k) ≠ 0)
    (P : Lines n → k[X]) (deg : ∀ i, (P i).natDegree < size F n)
    (dist : ∀ i, (P i).eval (c.fiber none).a = 0)
    (own : ∀ j l, (P j).eval (c.fiber (some (j,l))).a = 0)
    (agree : ∀ j l i i', j ≠ i → j ≠ i' →
      (P i).eval (c.fiber (some (j,l))).a = (P i').eval (c.fiber (some (j,l))).a)
    (i₀ : Lines n) :
    P i₀ = 0 := by
  have he (i : Lines n) : (∑ t, P t) = P i * C (n : k) := by
    rw [← sub_eq_zero]
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (row c i).inj
    · intro j
      rw [eval_sub, eval_finsetSum, eval_mul, eval_C, sub_eq_zero]
      match j with
      | none =>
        simp only [row, fromRow, dist, Finset.sum_const_zero, zero_mul]
      | some (⟨j,hj⟩,l) =>
        simp only [row, fromRow]
        rw [Fintype.sum_eq_add_sum_subtype_ne _ j, own, zero_add]
        calc
          _ = ∑ _t : {t // t ≠ j}, (P i).eval (c.fiber (some (j,l))).a :=
            Finset.sum_congr rfl fun t _ => agree _ _ _ _ t.2.symm hj
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, lines_ne_card,
            nsmul_eq_mul, mul_comm]
    · rw [card_inRow]
      refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ((natDegree_mul_C_le _ _).trans_lt (deg i)))
      refine (natDegree_sum_le ..).trans_lt ?_
      exact (Finset.sup_lt_iff (f := fun t => (P t).natDegree) (Nat.succ_pos _)).mpr
        (fun t _ => deg t)
  have h (i : Lines n) : P i = P i₀ :=
    mul_right_cancel₀ (C_ne_zero.mpr hn) ((he i).symm.trans (he i₀))
  have hh : ∑ _t : Lines n, P i₀ = ∑ t, P t := Finset.sum_congr rfl (fun i _ => (h i).symm)
  rw [he i₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, add_smul, one_smul,
    nsmul_eq_mul, map_natCast, mul_comm, add_eq_left] at hh
  exact hh

private lemma fiber_inj (D : F.Fiber) : Function.Injective
    (fun (v : Fin F.d → k) j => ∑ i, v i * D.root j ^ i.val) := by
  intro v w e
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero D.inj
  intro j
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
  exact congrFun e j

/-- Apply the degree count componentwise to the coefficients in Y. -/
private lemma box_zero (hn : (n : k) ≠ 0)
    (r : Lines n → F.Box (width F n) → k)
    (hd : ∀ i s, F.pert (r i) (c.point (none,s)) = 0)
    (ha : ∀ j l s i i', j ≠ i → j ≠ i' →
      F.pert (r i) (c.point (some (j,l),s)) *
        (block c i).prodPoly.eval (c.fiber (some (j,l))).a =
      F.pert (r i') (c.point (some (j,l),s)) *
        (block c i').prodPoly.eval (c.fiber (some (j,l))).a) :
    ∀ i q, r i q = 0 := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hw : 0 < width F n := by
    have := Nat.mul_le_mul_right F.gap (Nat.one_le_iff_ne_zero.mpr hn0)
    unfold width size
    omega
  let Q (s : Fin F.d) (i : Lines n) : k[X] := ∑ t, X ^ t.val * C (r i (s,t))
  let P s i := Q s i * (block c i).prodPoly
  let v i j s := (P s i).eval (c.fiber j).a
  have he (i j u) : ∑ s, v i j s * (c.fiber j).root u ^ s.val =
      F.pert (r i) (c.point (j,u)) * (block c i).prodPoly.eval (c.fiber j).a := by
    simp only [v,P,Q,eval_mul, eval_finsetSum, eval_pow, eval_X, eval_C, pert, Batch.point,
      Fiber.point_zero, Fiber.point_one, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl
  rintro i ⟨s,t⟩
  have hh : P s i = 0 := by
    refine incidence_zero c hn (P s) ?_ ?_ ?_ ?_ i
    · intro a
      refine natDegree_mul_le.trans_lt ?_
      rw [Batch.natDegree, Fintype.card_fin, ← width_add_gap F n hn0, add_lt_add_iff_right]
      refine (natDegree_sum_le ..).trans_lt ?_
      change Finset.univ.sup (fun b => (X ^ Fin.val b * C (r a (s,b))).natDegree) < _
      refine (Finset.sup_lt_iff hw).mpr (fun b _ => (natDegree_mul_C_le _ _).trans_lt ?_)
      rw [natDegree_X_pow]
      exact b.isLt
    · intro a
      have hv : v a none = 0 := fiber_inj (c.fiber none) <|
        funext (fun u => by simp [he, hd])
      exact congrFun hv s
    · intro j l
      have hb := (block c j).eval_prodPoly (.id _) (c.fiber (some (j,l))).a
      dsimp only [P]
      rw [eval_mul]
      exact mul_eq_zero_of_right _ (hb.trans <| Finset.prod_eq_zero (Finset.mem_univ l) (sub_self _))
    · intro j l i i' hi hi'
      have hv : v i (some (j,l)) = v i' (some (j,l)) := fiber_inj (c.fiber _) <|
        funext (fun u => (he ..).trans ((ha _ _ _ _ _ hi hi').trans (he ..).symm))
      exact congrFun hv s
  have hq : Q s i = 0 := (mul_eq_zero.mp hh).resolve_right (block c i).monic.ne_zero
  simpa [Q, coeff_X_pow, Fin.val_inj] using congrArg (fun q : k[X] => q.coeff t.val) hq

variable (F n) in
abbrev Index := Shared F n × Fin F.d

/-- All the points in a row, given a selection over the distinguished
fiber for each row and a single selection for the shared points. -/
def points {A : Type*} (z : Lines n → Fin F.d → A) (x : Index F n → A)
    (i : Lines n) : InRow F i × Fin F.d → A
  | (none,s) => z i s
  | (some (j,l), s) => x ((j,l),s)

private lemma pert_tan {m} {r : F.Box m → k[ε]} (hr : ∀ q, (r q).fst = 0)
    {x : Pair k[ε]} {x₀ : Pair k} (hx : ∀ i, (x i).fst = x₀ i) :
    F.pert r x = (0, F.pert (fun q => (r q).snd) x₀) := by
  ext <;> simp [pert, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum, hr, hx]

private lemma scaled_pert {m} (i : Lines n) (r : F.Box m → k[ε]) (hr : ∀ q, (r q).fst = 0)
    (x : Pair k[ε]) (x₀ : Pair k) (hx : ∀ i, (x i).fst = x₀ i)
    (hcut : (row c i).cut (algebraMap k k[ε]) r x = 0) :
    F.pert (fun q => (r q).snd) x₀ * (block c i).prodPoly.eval (x₀ 0) =
      (-c.prodPoly.eval₂ (algebraMap k k[ε]) (x 0)).snd := by
  rw [prodPoly_eq c i, eval₂_mul]
  have hb : ((block c i).prodPoly.eval₂ (algebraMap k k[ε]) (x 0)).fst =
      (block c i).prodPoly.eval (x₀ 0) := by
    rw [← hx]
    exact hom_eval₂ _ _ (TrivSqZeroExt.fstHom k k k).toRingHom _
  erw [Batch.cut, pert_tan hr hx, ← eq_neg_iff_add_eq_zero] at hcut
  erw [hcut, mul_neg, neg_neg]
  let b := (block c i).prodPoly.eval₂ (algebraMap k k[ε]) (x 0)
  let v := F.pert (fun q => (r q).snd) x₀
  let w : k[ε] := (0, v)
  change v * (block c i).prodPoly.eval (x₀ 0) = (b * w).snd
  rw [mul_comm, ← hb]
  change b.fst * v = b.fst * v + b.snd * 0
  rw [mul_zero, add_zero]

private lemma other (hn : n ≠ 0) (i : Lines n) : ∃ j, j ≠ i :=
  let ⟨⟨j,hj⟩⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card {j // j ≠ i} from
    (lines_ne_card i).symm ▸ Nat.pos_of_ne_zero hn)
  ⟨j,hj⟩

private lemma tangent (hn : (n : k) ≠ 0)
    (x : Index F n → Pair k[ε])
    (hx : ∀ u t, (x u t).fst = c.point (some u.1, u.2) t)
    (he : ∀ u, F.eval (algebraMap k k[ε]) (x u) = 0)
    (r : Lines n → F.Box (width F n) → k[ε]) (hr : ∀ i q, (r i q).fst = 0)
    (hcut : ∀ i j, (row c i).cut (algebraMap k k[ε]) (r i)
      (points (fun _ s => algebraMap k k[ε] ∘ c.point (none,s)) x i j) = 0) :
    (∀ u t, (x u t).snd = 0) ∧ ∀ i q, (r i q).snd = 0 := by
  have hh : ∀ i q, (r i q).snd = 0 := by
    refine box_zero c hn (fun i q => (r i q).snd) ?_ ?_
    · intro i s
      have h := hcut i (none,s)
      rw [points, Batch.cut, pert_tan (hr i) (x₀ := c.point (none,s)) (fun _ => rfl),
        Batch.eval_prodPoly] at h
      have hu : ∏ j, ((algebraMap k k[ε] ∘ c.point (none,s)) 0 -
          algebraMap k k[ε] ((row c i).fiber j).a) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ none) (sub_self _)
      erw [hu, zero_add] at h
      exact congrArg TrivSqZeroExt.snd h
    · intro j l s i i' h h'
      exact (scaled_pert c i _ (hr i) _ _ (hx ((j,l),s))
        (hcut i (some (⟨j,h⟩,l),s))).trans
        (scaled_pert c i' _ (hr i') _ _ (hx ((j,l),s))
          (hcut i' (some (⟨j,h'⟩,l),s))).symm
  refine ⟨?_,hh⟩
  rintro ⟨⟨j,l⟩,s⟩
  obtain ⟨i,hi⟩ := other (by rintro rfl; simp at hn) j
  apply (row c i).tangent (m := width F n) (some (⟨j,hi.symm⟩,l),s) _ (hx _)
  rw [← show r i = 0 from funext fun q => TrivSqZeroExt.ext (hr i q) (hh i q)]
  exact ⟨he _, hcut i (some (⟨j,hi.symm⟩,l),s)⟩

/-! ### Deformation of incidence -/

variable (F n) in
abbrev Param := Lines n × Fin F.d × Fin 2

variable (F n) in
abbrev Var := (Index F n × Fin 2) ⊕ (Lines n × F.Box (width F n))

variable (F n) in
abbrev Eqn := Index F n ⊕ (Σ i : Lines n, InRow F i × Fin F.d)

private lemma card_eq (hn : n ≠ 0) : Nat.card (Var F n) = Nat.card (Eqn F n) := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  unfold Var Eqn
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_prod, card_inRow, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  rw [← width_add_gap F n hn]
  ring

def sys (f : k →+* R) (z : Param F n → R) (x : Var F n → R) : Eqn F n → R
  | .inl u => F.eval f (fun t => x (.inl (u,t)))
  | .inr ⟨i,j⟩ => (row c i).cut f (fun q => x (.inr (i,q)))
      (points (fun i s t => z (i,s,t)) (fun u t => x (.inl (u,t))) i j)

lemma sys_nat (f : k →+* R) (g : R →+* S)
    (z : Param F n → R) (x : Var F n → R) (j : Eqn F n) :
    g (sys c f z x j) = sys c (g.comp f) (g ∘ z) (g ∘ x) j := by
  match j with
  | .inl u => exact F.map_eval f g (fun t => x (.inl (u,t)))
  | .inr ⟨_,(_,_)⟩ =>
    rw [sys, sys, Batch.map_cut]
    rename_i u _
    cases u <;> rfl

def baseParam (z : Param F n) : k := c.point (none,z.2.1) z.2.2

def baseVar : Var F n → k
  | .inl (u,t) => c.point (some u.1,u.2) t
  | .inr _ => 0

lemma base_sol (j : Eqn F n) :
    sys c (.id k) (baseParam c) (baseVar c) j = 0 := by
  match j with
  | .inl u => exact (c.fiber (some u.1)).eval_point u.2
  | .inr ⟨i,(j,s)⟩ =>
    have := ((row c i).solution_point (width F n) (j,s)).2
    cases j <;> exact this

lemma base_tangent (hn : (n : k) ≠ 0) (x : Var F n → k[ε])
    (hx : ∀ i, (x i).fst = baseVar c i)
    (h : ∀ j, sys c (algebraMap k k[ε]) (algebraMap k k[ε] ∘ baseParam c) x j = 0) :
    ∀ i, (x i).snd = 0 := by
  have ht := tangent c hn (fun u t => x (.inl (u,t)))
    (fun _ _ => hx _) (fun u => h (.inl u))
    (fun i q => x (.inr (i,q))) (fun _ _ => hx _) (fun i j => h (.inr ⟨i,j⟩))
  rintro (⟨u,t⟩|⟨i,q⟩)
  · exact ht.1 u t
  · exact ht.2 i q

variable {L : Type} [Field L]

theorem deform (hn : (n : k) ≠ 0) [IsAlgClosed L] (p : Place L k)
    (f : k →+* L) (hf : ∀ a, p.Maps (f a) a)
    (z : Lines n → Fin F.d → Pair L)
    (hz : ∀ i s t, p.Maps (z i s t) (c.point (none,s) t))
    (he : ∀ i s, F.eval f (z i s) = 0) :
    ∃ (r : Lines n → F.Box (width F n) → L) (x : Index F n → Pair L),
      (∀ i q, p.Maps (r i q) 0) ∧
      (∀ i j, (row c i).Solution f (r i) (points z x i j)) ∧
      (∀ i j t, p.Maps (points z x i j t) ((row c i).point j t)) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨v,hv,hp⟩ := p.lift_of_dual f hf (card_eq hn0)
    (sys c) (sys_nat c) (baseParam c) (fun a => z a.1 a.2.1 a.2.2)
    (fun _ => hz _ _ _) (baseVar c) (base_sol c) (base_tangent c hn)
  refine ⟨(fun i q => v (.inr (i,q))), (fun u t => v (.inl (u,t))), fun _ _ => hp _,
    fun i j => ⟨?_, hv (.inr ⟨i,j⟩)⟩, ?_⟩
  · rcases j with ⟨(_|⟨j,l⟩),s⟩
    · exact he i s
    · exact hv (.inl ((j,l),s))
  · rintro i ⟨(_|⟨j,l⟩),s⟩ t
    · exact hz i s t
    · exact hp (.inl (((j,l),s),t))

/-! ### Consequence for zero cycles -/

variable {G : Type*} [AddCommGroup G]

/-- The sum of values on every near-base cut is zero. -/
def Relations (F : Plane k) (p : Place L k) (f : k →+* L) (δ : Pair L → G) : Prop :=
  ∀ {ι : Type} [Fintype ι] (D : F.Batch ι) (m : ℕ), m + F.gap ≤ Fintype.card ι →
    ∀ r : F.Box m → L, (∀ u, p.Maps (r u) 0) →
      ∀ x : ι × Fin F.d → Pair L,
        (∀ j, D.Solution f r (x j)) →
        (∀ j t, p.Maps (x j t) (D.point j t)) →
        ∑ j, δ (x j) = 0

variable [IsAlgClosed L] {p : Place L k} {f : k →+* L} {δ : Pair L → G}

/-- The sum is zero also on an arbitrarily deformed distinguished fiber. -/
theorem fiber_sum (hn : (n : k) ≠ 0) (hf : ∀ a, p.Maps (f a) a)
    (kill : ∀ g : G, n • g = 0)
    (rel : Relations F p f δ)
    (z : Fin F.d → Pair L)
    (hz : ∀ s t, p.Maps (z s t) (c.point (none,s) t))
    (he : ∀ s, F.eval f (z s) = 0) :
    ∑ s, δ (z s) = 0 := by
  obtain ⟨r,x,hr,hx,hp⟩ := deform c hn p f hf (fun _ => z) (fun _ => hz) (fun _ => he)
  let S := ∑ s, δ (z s)
  let A (j : Lines n) := ∑ l, ∑ s, δ (x ((j,l),s))
  have hrow (i : Lines n) : S + ∑ j : {j // j ≠ i}, A j = 0 := by
    have hm : width F n + F.gap ≤ Fintype.card (InRow F i) := by
      have hn0 : n ≠ 0 := by rintro rfl; simp at hn
      rw [width_add_gap F n hn0, card_inRow]
    have h := rel (row c i) _ hm (r i) (hr i) _ (hx i) (hp i)
    rw [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_prod_type] at h
    exact h
  let v := S + ∑ j, A j
  have hv (i) : A i = v := by
    dsimp only [v]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i, add_left_comm, hrow, add_zero]
  have e : S + ∑ _j : {j : Lines n // j ≠ 0}, v = 0 := by simpa only [hv] using hrow 0
  rwa [Finset.sum_const, Finset.card_univ, lines_ne_card, kill, add_zero] at e

/-- Constancy at any point specializing to the distinguished fiber. -/
theorem constant (hn : (n : k) ≠ 0) (hf : ∀ a, p.Maps (f a) a)
    (kill : ∀ g : G, n • g = 0)
    (rel : Relations F p f δ)
    (x : Pair L) (s : Fin F.d)
    (he : F.eval f x = 0)
    (hx : ∀ t, p.Maps (x t) (c.point (none,s) t)) :
    δ x = δ (f ∘ c.point (none,s)) := by
  let z i := f ∘ c.point (none,i)
  have hez (i) : F.eval f (z i) = 0 :=
    (F.map_eval (.id _) f _).symm.trans
      (by rw [Batch.point, Fiber.eval_point, map_zero])
  let w i := if i = s then x else z i
  have h1 := fiber_sum c hn hf kill rel z (fun _ _ => hf _) hez
  have h2 := fiber_sum c hn hf kill rel w
    (by intro i t; dsimp only [w]; split
        · rename_i h; subst i; exact hx t
        · exact hf _)
    (by intro i; dsimp only [w]; split <;> [exact he; exact hez _])
  have e := h2.trans h1.symm
  conv at e => lhs; rw [Fintype.sum_eq_add_sum_subtype_ne _ s]
  conv at e => rhs; rw [Fintype.sum_eq_add_sum_subtype_ne _ s]
  have eq (i : {i // i ≠ s}) : w i = z i := ite_eq_right i.2
  simp only [eq, add_left_inj, show w s = x from ite_eq_left rfl] at e
  exact e

end OAI.NumberTheory.Transcendence.RZ.Plane.Incidence
