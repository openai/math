module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Exchange
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Triangular
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Affine substitutions on joint clocks and operator filtration

Upper affine substitutions preserve all masks. Their conjugation
action—also for rectangular operators—preserves the filtration, since
for any chosen origin we may change the origin on the other side of the
substitution and just need the support of a linear substitution.

Thus we get gauges. We also give basic operation and base-change lemmas.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Clock

open PolyAction MvPolynomial
open scoped Matrix

variable {I C Y : Type} {R S : Type*}

section
variable [CommSemiring R]
variable {M N : Matrix (Alphabet I C Y) (Alphabet I C Y) R}

namespace Upper

theorem grade_single_le (h : Upper M) (i : I) (c : Option C) {x y} (hxy : M x y ≠ 0) :
    grade i c (Finsupp.single y 1) ≤ grade i c (Finsupp.single x 1) := by
  classical
  cases c with
  | none => simp [totalGrade_single, h.sample_eq hxy]
  | some c =>
    by_cases hy : y = (.inl c, i)
    · subst y; rw [h.scalar_eq hxy]
    · simp [Finsupp.single_apply, hy]

theorem inFlag (h : Upper M) {x y} (hxy : M x y ≠ 0)
    {i : I} {c : C} (hx : InFlag i c x) : InFlag i c y := by
  rcases y with ⟨c' | z, j⟩
  · rwa [h.scalar_eq hxy] at hx
  · change j = i
    rw [← show x.2 = j from h.sample_eq hxy]
    rcases x with ⟨c' | z', j'⟩
    · exact hx.1
    · exact hx

theorem flag_single_le (h : Upper M) (i : I) (c : C) {x y} (hxy : M x y ≠ 0) :
    flag i c (Finsupp.single x 1) ≤ flag i c (Finsupp.single y 1) := by
  classical
  rw [flag_single, flag_single]
  split
  · rename_i hx
    rw [ite_eq_left (h.inFlag hxy hx)]
  · exact Nat.zero_le _

variable [Fintype I] [Fintype C] [Fintype Y]

theorem grade_le_of_affine (h : Upper M) {v : Alphabet I C Y → R} (i : I) (c : Option C)
    {d e : Mon I C Y} (he : e ∈ (monoEval d (affine M v)).support) :
    grade i c e ≤ grade i c d := by
  refine mem_support_monoEval_affine_rel (fun a b ↦ grade i c b ≤ grade i c a)
    le_rfl ?_ (fun _ _ ↦ h.grade_single_le i c) ?_ he
  · intro _ _ _ _ h₁ h₂; rw [map_add, map_add]; exact add_le_add h₁ h₂
  · intro _ _; rw [map_zero]; exact Nat.zero_le _

theorem closedOn (h : Upper M) (k : Clock I C Y) (v : Alphabet I C Y → R) :
    ClosedOn (Idx.val (k := k)) (Idx.val (k := k)) (affine M v) :=
  fun d e he ↦ ⟨⟨e, fun i c ↦ (h.grade_le_of_affine i c he).trans (d.mem i c)⟩, rfl⟩

theorem flag_le_of_linear (h : Upper M) (i : I) (c : C)
    {d e : Mon I C Y} (he : e ∈ (monoEval d (affine M 0)).support) :
    flag i c d ≤ flag i c e := by
  refine mem_support_monoEval_affine_rel (fun a b ↦ flag i c a ≤ flag i c b)
    le_rfl ?_ (fun _ _ ↦ h.flag_single_le i c) (fun _ hn ↦ (hn rfl).elim) he
  intro _ _ _ _ h₁ h₂; rw [map_add, map_add]; exact add_le_add h₁ h₂

end Upper

variable [Fintype I] [Fintype C] [Fintype Y] (k : Clock I C Y)

theorem aff_apply (M : Matrix (Alphabet I C Y) (Alphabet I C Y) R) (v) (d e) :
    k.aff M v d e = coeff d.val (monoEval e.val (affine M v)) := rfl

theorem aff_mul (h : Upper N) (M : Matrix (Alphabet I C Y) (Alphabet I C Y) R)
    (v w : Alphabet I C Y → R) :
    k.aff M v * k.aff N w = k.aff (N * M) (N *ᵥ v + w) := by
  rw [aff, aff, aff, ← Matrix.transpose_mul,
    subMat_mul_of_closed Idx.val_injective (h.closedOn k w)]
  simp_rw [bind₁_affine_affine]

theorem aff_map [CommSemiring S] (M : Matrix (Alphabet I C Y) (Alphabet I C Y) R)
    (v) (f : R →+* S) :
    (k.aff M v).map f = k.aff (M.map f) (f ∘ v) := by
  rw [aff, Matrix.transpose_map, map_subMat, aff]
  simp_rw [map_affine]

theorem aff_zero_map [CommSemiring S] (M : Matrix (Alphabet I C Y) (Alphabet I C Y) R)
    (f : R →+* S) :
    (k.aff M 0).map f = k.aff (M.map f) 0 := by
  rw [aff_map, show f ∘ (0 : Alphabet I C Y → R) = 0 from funext fun _ ↦ map_zero f]

theorem aff_rise (h : Upper M) (v : Alphabet I C Y → R) : Routed RiseRel (k.aff M v) :=
  fun _ _ hne i c ↦ Nat.add_le_add_right
    (h.grade_le_of_affine i c (mem_support_iff.mpr hne)) _

theorem aff_zero_drop (h : Upper M) : Routed (DropRel 0) (k.aff M 0) :=
  fun _ _ hne i c ↦ h.flag_le_of_linear i c (mem_support_iff.mpr hne)

theorem shift_mul_aff (h : Upper M) (u v : Alphabet I C Y → R) :
    k.shift u * k.aff M v = k.aff M (M *ᵥ u + v) := by
  classical
  rw [shift_eq, aff_mul _ h, Matrix.mul_one]

theorem aff_mul_shift (M : Matrix (Alphabet I C Y) (Alphabet I C Y) R)
    (v u : Alphabet I C Y → R) :
    k.aff M v * k.shift u = k.aff M (v + u) := by
  classical
  rw [shift_eq, aff_mul _ Upper.one, Matrix.one_mul, Matrix.one_mulVec]

theorem aff_comm_shift (h : Upper M) (v) {u : Alphabet I C Y → R}
    (hu : ∀ y i, u (.inr y, i) = 0) :
    k.aff M v * k.shift u = k.shift u * k.aff M v := by
  rw [aff_mul_shift, shift_mul_aff _ h, h.mulVec_eq hu, add_comm]

theorem shift_mul (u v : Alphabet I C Y → R) :
    k.shift u * k.shift v = k.shift (u + v) := by
  classical
  rw [k.shift_eq u, aff_mul_shift, shift_eq]

theorem shift_map [CommSemiring S] (u : Alphabet I C Y → R) (f : R →+* S) :
    (k.shift u).map f = k.shift (f ∘ u) := by
  classical
  rw [shift_eq, aff_map, Matrix.map_one _ (map_zero f) (map_one f), shift_eq]

theorem shift_rise (u : Alphabet I C Y → R) : Routed RiseRel (k.shift u) := by
  classical
  rw [shift_eq]
  exact aff_rise _ Upper.one _

theorem shift_apply (u : Alphabet I C Y → R) (d e : k.Idx) :
    k.shift u d e = (e.val.choose d.val : R) * monoEval (e.val - d.val) u := by
  classical
  rw [shift_eq, aff_apply]
  exact coeff_monoEval_affine_shift ..

theorem shift_zero_row (u : Alphabet I C Y → R) (e : k.Idx) :
    k.shift u 0 e = monoEval e.val u := by
  simp [shift_apply]

theorem shift_eq_zero (u : Alphabet I C Y → R) {d e : k.Idx} (h : ¬d.val ≤ e.val) :
    k.shift u d e = 0 := by
  rw [shift_apply, Finsupp.choose_eq_zero_iff.mpr h, Nat.cast_zero, zero_mul]

theorem yLift_mul (M N : I → Matrix Y Y R) :
    k.yLift (fun i ↦ M i * N i) = k.yLift N * k.yLift M := by
  rw [yLift, yLift, yLift, aff_mul _ (yMat_upper M), Matrix.mulVec_zero, zero_add, yMat_mul]

theorem yLift_map [CommSemiring S] (M : I → Matrix Y Y R) (f : R →+* S) :
    (k.yLift M).map f = k.yLift (fun i ↦ (M i).map f) := by
  rw [yLift, aff_zero_map, yMat_map, yLift]

variable [DecidableEq I] [DecidableEq C] [DecidableEq Y]

@[simp] theorem aff_one : k.aff (R := R) 1 0 = 1 := by
  rw [aff, affine_one, subMat_X _ Idx.val_injective, Matrix.transpose_one]

theorem shift_zero : k.shift (R := R) 0 = 1 := by
  rw [shift_eq, aff_one]

theorem yLift_one : k.yLift (R := R) (fun _ ↦ 1) = 1 := by
  rw [yLift, yMat_one, aff_one]

end

/-! ## Recentering, products, base change -/

variable [Fintype I] [Fintype C] [Fintype Y] [CommRing R] [CommRing S]
variable {a b c : Clock I C Y} {q r : I → ℕ}

/-- Express an operator relative to another origin. -/
def center (u : Alphabet I C Y → R) (F : Matrix b.Idx a.Idx R) : Matrix b.Idx a.Idx R :=
  b.shift u * F * a.shift (-u)

theorem center_mul_shift (u : Alphabet I C Y → R) (F : Matrix b.Idx a.Idx R) :
    center u F * a.shift u = b.shift u * F := by
  classical
  rw [center, Matrix.mul_assoc, shift_mul, neg_add_cancel, shift_zero, Matrix.mul_one]

theorem center_one [DecidableEq I] [DecidableEq C] [DecidableEq Y]
    (u : Alphabet I C Y → R) : center u (1 : Matrix a.Idx a.Idx R) = 1 := by
  rw [center, Matrix.mul_one, shift_mul, add_neg_cancel, shift_zero]

theorem center_mul (u : Alphabet I C Y → R)
    (F : Matrix c.Idx b.Idx R) (G : Matrix b.Idx a.Idx R) :
    center u (F * G) = center u F * center u G := by
  rw [center, center.eq_1 u G, ← Matrix.mul_assoc (center u F), ← Matrix.mul_assoc (center u F),
    center_mul_shift, Matrix.mul_assoc (c.shift u) F G]

@[simp] theorem zero_center (F : Matrix b.Idx a.Idx R) : center 0 F = F := by
  classical simp [center, shift_zero]

theorem center_center (u v : Alphabet I C Y → R) (F : Matrix b.Idx a.Idx R) :
    center u (center v F) = center (u + v) F := by
  simp only [center, neg_add_rev, ← shift_mul, Matrix.mul_assoc]

theorem center_map (u : Alphabet I C Y → R) (F : Matrix b.Idx a.Idx R) (f : R →+* S) :
    (center u F).map f = center (f ∘ u) (F.map f) := by
  have h : f ∘ (-u) = -(f ∘ u) := funext fun _ ↦ map_neg f _
  rw [center, Matrix.map_mul, Matrix.map_mul, shift_map, shift_map, h, center]

/-- Recentering by an indeterminate shift. Specializes to all rings. -/
def symbol (F : Matrix b.Idx a.Idx R) : Matrix b.Idx a.Idx (MvPolynomial (Alphabet I C Y) R) :=
  center X (F.map MvPolynomial.C)

theorem eval₂_symbol (F : Matrix b.Idx a.Idx R) (f : R →+* S) (u : Alphabet I C Y → S) :
    (symbol F).map (eval₂Hom f u) = center u (F.map f) := by
  rw [symbol, center_map]
  rw [show (eval₂Hom f u) ∘ X = u from funext (eval₂Hom_X' f u)]
  exact congrArg (center u) (Matrix.ext fun i j ↦ eval₂Hom_C f u (F i j))

theorem eval_symbol (F : Matrix b.Idx a.Idx R) (u : Alphabet I C Y → R) :
    (symbol F).map (eval u) = center u F :=
  eval₂_symbol F (RingHom.id R) u

namespace Filtered

variable {F : Matrix b.Idx a.Idx R}

theorem drop_center (h : Filtered q F) (u : Alphabet I C Y → R) :
    Routed (DropRel q) (center u F) :=
  h.drop u

theorem drop_here (h : Filtered q F) : Routed (DropRel q) F := by
  simpa only [zero_center] using h.drop_center 0

theorem one [DecidableEq I] [DecidableEq C] [DecidableEq Y] :
    Filtered q (1 : Matrix a.Idx a.Idx R) where
  rise := .one RiseRel.refl
  drop u := by
    change Routed _ (center u 1)
    rw [center_one]
    exact .one DropRel.refl

theorem mul {F : Matrix c.Idx b.Idx R} {G : Matrix b.Idx a.Idx R}
    (h : Filtered q F) (h' : Filtered r G) :
    Filtered (q + r) (F * G) where
  rise := h.rise.mul h'.rise (fun _ _ _ ↦ RiseRel.trans)
  drop u := by
    change Routed _ (center u (F * G))
    rw [center_mul]
    exact (h.drop_center u).mul (h'.drop_center u) (fun _ _ _ ↦ DropRel.trans)

variable [Infinite R] [IsDomain R] in
theorem drop_symbol (h : Filtered q F) : Routed (DropRel q) (symbol F) := by
  intro x y hne
  by_contra hxy
  apply hne
  apply MvPolynomial.funext
  intro u
  rw [map_zero]
  change (symbol F).map (eval u) x y = 0
  rw [eval_symbol]
  exact (h.drop_center u).eq_zero hxy

theorem map [Infinite R] [IsDomain R] (h : Filtered q F) (f : R →+* S) :
    Filtered q (F.map f) where
  rise := h.rise.map f (map_zero f)
  drop u := by
    change Routed _ (center u (F.map f))
    rw [← eval₂_symbol]
    exact h.drop_symbol.map _ (map_zero _)

theorem center (h : Filtered q F) (u : Alphabet I C Y → R) :
    Filtered q (center u F) where
  rise :=
    let h₁ : Routed RiseRel (b.shift u * F) :=
      (shift_rise b u).mul h.rise (fun _ _ _ ↦ RiseRel.trans)
    h₁.mul (shift_rise a _) (fun _ _ _ ↦ RiseRel.trans)
  drop v := by
    change Routed _ (Clock.center v (Clock.center u F))
    rw [center_center]
    exact h.drop_center _

end Filtered

/-! ## Gauge conjugation -/

variable {M N : Matrix (Alphabet I C Y) (Alphabet I C Y) R}
    {v w : Alphabet I C Y → R}

theorem center_aff (k : Clock I C Y) (hM : Upper M) (v u : Alphabet I C Y → R) :
    center u (k.aff M v) = k.aff M (M *ᵥ u + v - u) := by
  rw [center, shift_mul_aff _ hM, aff_mul_shift, sub_eq_add_neg]

variable [DecidableEq I] [DecidableEq C] [DecidableEq Y]

theorem inverse_vec (hMN : M * N = 1) (h : M *ᵥ w + v = 0) :
    N *ᵥ v + w = 0 := by
  have hNM : N * M = 1 := mul_eq_one_comm.mp hMN
  rw [add_comm] at h
  apply_fun (N *ᵥ ·) at h
  rwa [Matrix.mulVec_add, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec, Matrix.mulVec_zero] at h

theorem center_aff_conj (hM : Upper M) (hN : Upper N)
    (hMN : M * N = 1) (h : M *ᵥ w + v = 0)
    (u : Alphabet I C Y → R) (F : Matrix b.Idx a.Idx R) :
    center u (b.aff M v * F * a.aff N w) =
      b.aff M 0 * center (M *ᵥ u + v) F * a.aff N 0 := by
  let t := M *ᵥ u + v
  have left : b.shift u * b.aff M v = b.aff M 0 * b.shift t := by
    rw [shift_mul_aff _ hM, aff_mul_shift, zero_add]
  have right : a.aff N w * a.shift (-u) = a.shift (-t) * a.aff N 0 := by
    have hu : N *ᵥ t + w = u := by
      rw [show t = M *ᵥ u + v from rfl, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        mul_eq_one_comm.mp hMN, Matrix.one_mulVec, add_assoc, inverse_vec hMN h, add_zero]
    rw [aff_mul_shift, shift_mul_aff _ hN, add_zero, Matrix.mulVec_neg]
    rw [show w + -u = -(N *ᵥ t) by rw [← hu, neg_add_rev, add_neg_cancel_left]]
  rw [center, ← Matrix.mul_assoc (b.shift u), ← Matrix.mul_assoc (b.shift u), left,
    Matrix.mul_assoc _ (a.aff N w), right]
  simp only [Matrix.mul_assoc, center, t]

theorem Filtered.aff_conj {F : Matrix b.Idx a.Idx R}
    (hF : Filtered q F) (hM : Upper M) (hN : Upper N)
    (hMN : M * N = 1) (h : M *ᵥ w + v = 0) :
    Filtered q (b.aff M v * F * a.aff N w) where
  rise :=
    let h₁ : Routed RiseRel (b.aff M v * F) :=
      (aff_rise _ hM _).mul hF.rise (fun _ _ _ ↦ RiseRel.trans)
    h₁.mul (aff_rise _ hN _) (fun _ _ _ ↦ RiseRel.trans)
  drop u := by
    change Routed _ (Clock.center u _)
    rw [center_aff_conj hM hN hMN h]
    rw [show q = 0 + q + 0 by simp]
    refine Routed.mul (p := DropRel (0 + q)) ?_ (aff_zero_drop _ hN)
      (fun _ _ _ ↦ DropRel.trans)
    exact (aff_zero_drop _ hM).mul (hF.drop_center _) (fun _ _ _ ↦ DropRel.trans)

namespace Gauge

def ofAffine (hM : Upper M) (hN : Upper N) (hMN : M * N = 1) (h : M *ᵥ w + v = 0) :
    Gauge I C Y R where
  g k := k.aff M v
  back k := k.aff N w
  g_back k := by rw [aff_mul _ hN, mul_eq_one_comm.mp hMN, inverse_vec hMN h, aff_one]
  back_g k := by rw [aff_mul _ hM, hMN, h, aff_one]
  comm_shift k := aff_comm_shift k hM v
  conj hF := hF.aff_conj hM hN hMN h
  back_conj hF := hF.aff_conj hN hM (mul_eq_one_comm.mp hMN) (inverse_vec hMN h)

theorem ofAffine_g (hM : Upper M) (hN : Upper N) (hMN : M * N = 1) (h : M *ᵥ w + v = 0)
    (k : Clock I C Y) :
    (ofAffine hM hN hMN h).g k = k.aff M v := rfl

theorem ofAffine_back (hM : Upper M) (hN : Upper N) (hMN : M * N = 1) (h : M *ᵥ w + v = 0)
    (k : Clock I C Y) :
    (ofAffine hM hN hMN h).back k = k.aff N w := rfl

theorem back_comm_shift (G : Gauge I C Y R) (k : Clock I C Y)
    (hv : ∀ y i, v (.inr y, i) = 0) :
    G.back k * k.shift v = k.shift v * G.back k := by
  calc
    _ = G.back k * (k.shift v * G.g k) * G.back k := by
      simp only [Matrix.mul_assoc, g_back, Matrix.mul_one]
    _ = _ := by
      rw [← G.comm_shift k hv, ← Matrix.mul_assoc (G.back k), back_g, Matrix.one_mul]

end Gauge
end OAI.NumberTheory.Transcendence.CurvePeriods.Clock
