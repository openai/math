module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.Density
public import OAI.NumberTheory.Transcendence.MumfordTate.E.MeasureOrbitDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Arch
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import OAI.NumberTheory.Transcendence.MumfordTate.E.OrbitTransport
import OAI.NumberTheory.Transcendence.Groups.RSys.Weaken
import OAI.NumberTheory.Transcendence.Groups.RSys.Sandwich
import OAI.NumberTheory.Transcendence.Torsion.Integralizable
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Choose.Central

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E.Duality

open Matrix Finset

variable {ι : Type*} [Fintype ι]

def pair (v : ι → ZHat) : (ι → QZ) →+ QZ where
  toFun x := ∑ i, v i • x i
  map_zero' := by simp
  map_add' x y := by simp [smul_add, sum_add_distrib]

lemma pair_apply (v : ι → ZHat) (x : ι → QZ) :
    pair v x = ∑ i, v i • x i := rfl

lemma pair_mv {κ : Type*} [Fintype κ] (v : ι → ZHat) (A : Matrix ι κ ZHat) (x : κ → QZ) :
    pair v (mv A x) = pair (Aᵀ *ᵥ v) x := by
  simp only [pair_apply, mv_apply, mulVec, dotProduct, transpose_apply, sum_smul,
    smul_sum, ← mul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [mul_comm]

lemma pair_nsmul (d : ℕ) (v : ι → ZHat) (x : ι → QZ) :
    pair v (d • x) = pair (d • v) x := by
  simp only [pair_apply, Pi.smul_apply]
  exact sum_congr rfl fun i _ => by rw [smul_comm, smul_assoc]

lemma pair_ofZMod {m : ℕ} [NeZero m] (v : ι → ZHat) (x : ι → ZMod m) :
    pair v (QZ.ofZMod m ∘ x) = QZ.ofZMod m ((ZHat.mod m ∘ v) ⬝ᵥ x) := by
  rw [pair_apply, dotProduct, map_sum]
  exact sum_congr rfl fun i _ => QZ.smul_ofZMod m _ _

def orth (S : Set (ι → ZHat)) : AddSubgroup (ι → QZ) where
  carrier := {x | ∀ v ∈ S, pair v x = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy v hv := by rw [map_add, hx v hv, hy v hv, add_zero]
  neg_mem' hx v hv := by rw [map_neg, hx v hv, neg_zero]

lemma mem_dual_tor [DecidableEq ι] (U : Summand ι) (x : ι → QZ) :
    x ∈ U.dual.tor ↔ x ∈ orth (U.over ZHat) := by
  obtain ⟨m, hm, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (QZ.torsion_vec x)
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨y, rfl⟩ := QZ.exists_ofZMod_vec hx
  rw [U.dual.mem_tor_ofZMod, U.dual.mem_over_dual, U.dual_dual]
  constructor
  · intro h v hv
    rw [pair_ofZMod, h _ (U.map_mem_over _ hv), map_zero]
  · intro h w hw
    obtain ⟨v, hv, rfl⟩ := (U.mem_iff_lift (ZHat.mod m).toAddMonoidHom
      (ZHat.surjective_mod m) w).mp hw
    have e := h v hv
    rw [pair_ofZMod, QZ.ofZMod_eq_zero] at e
    exact e

lemma character_vec {m : ℕ} [NeZero m] (f : (ι → ZMod m) →+ QZ) :
    ∃ x : ι → QZ, ∀ v, f (ZHat.mod m ∘ v) = pair v x := by
  classical
  refine ⟨fun i => f (Pi.single i 1), fun v => ?_⟩
  rw [pair_apply, ← univ_sum_single (ZHat.mod m ∘ v), map_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi : m • f (Pi.single i 1) = 0 := by
    rw [← map_nsmul, ← map_zero f]
    congr 1
    ext
    simp [nsmul_eq_mul]
  rw [ZHat.smul_eq_nsmul _ hi, ← map_nsmul]
  congr 1
  ext j; by_cases j = i <;> simp [*, nsmul_eq_mul]

lemma mem_of_orth {U : AddSubgroup (ι → ZHat)} (hc : IsClosed (U : Set (ι → ZHat)))
    {v : ι → ZHat} (h : ∀ x ∈ orth U, pair v x = 0) : v ∈ U := by
  refine closed_mem_of_mod hc (fun m => ?_)
  let K := U.map (entrywise (ι := ι) (ZHat.mod m)).toAddMonoidHom
  let q := QuotientAddGroup.mk' K
  suffices q (ZHat.mod m ∘ v) = 0 from (QuotientAddGroup.eq_zero_iff _).mp this
  refine CharacterModule.eq_zero_of_character_apply (fun f => ?_)
  change (ι → ZMod m) ⧸ K →+ QZ at f
  obtain ⟨x, hx⟩ := character_vec (f.comp q)
  refine (hx v).trans (h x (fun w hw => ?_))
  have e : q (ZHat.mod m ∘ w) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨w, hw, rfl⟩
  rw [← hx, AddMonoidHom.comp_apply, e, map_zero]

/-! ### The Fourier kernel -/

open Complex
open scoped Real

def rep (x : QZ) : ℚ := (AddCircle.equivIco (1:ℚ) (-(1/2)) x).val

lemma rep_mk (x : QZ) : QZ.mk (rep x) = x := AddCircle.coe_equivIco

lemma abs_rep_le (x : QZ) : |(rep x : ℝ)| ≤ 1 / 2 := by
  suffices |rep x| ≤ 1 / 2 by simpa using (Rat.cast_le (K := ℝ)).mpr this
  obtain ⟨h, h'⟩ := (AddCircle.equivIco (1:ℚ) (-(1/2)) x).property
  exact abs_le.mpr ⟨h, h'.le.trans (by norm_num)⟩

def toCircle : QZ →+ AddCircle (1:ℝ) :=
  QuotientAddGroup.map _ _ (Rat.castHom ℝ).toAddMonoidHom (by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by simp⟩)

def χ : AddChar QZ ℂ :=
  Circle.coeHom.compAddChar (AddCircle.toCircle_addChar.compAddMonoidHom toCircle)

lemma χ_norm (x : QZ) : ‖χ x‖ = 1 :=
  Circle.norm_coe _

lemma χ_re (x : QZ) : (χ x).re = Real.cos (2 * π * rep x) := by
  have e : χ (QZ.mk (rep x)) = exp ((2 * π / 1 * rep x : ℝ) * I) := rfl
  rw [rep_mk] at e
  rw [e, div_one, exp_ofReal_mul_I_re]

lemma χ_bound (x : QZ) : ‖χ x + 1‖ ^ 2 / 4 ≤ 1 - 4 * (rep x : ℝ)^2 := by
  have h : |2 * π * (rep x : ℝ)| ≤ π := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    exact (mul_le_mul_of_nonneg_left (abs_rep_le x) (by positivity)).trans (by linarith)
  rw [Complex.sq_norm, normSq_add, normSq_eq_norm_sq, χ_norm, normSq_one, map_one, mul_one, χ_re]
  grw [Real.cos_le_one_sub_mul_cos_sq h]
  exact le_of_eq (by field_simp; ring)

lemma χ_eq_one {x : QZ} (h : χ x = 1) : x = 0 := by
  have hh := χ_bound x
  rw [h, one_add_one_eq_two, norm_ofNat] at hh
  have hh' : (rep x : ℝ)^2 = 0 := by linarith [sq_nonneg (rep x : ℝ)]
  rw [← rep_mk x, Rat.cast_eq_zero.mp (sq_eq_zero_iff.mp hh'), map_zero]

variable (n : ℕ)

def kernel (x : QZ) : ℂ :=
  (χ x + 1)^(2*n) * χ (-(n • x)) / 4^n

lemma norm_kernel (x : QZ) : ‖kernel n x‖ = (‖χ x + 1‖^2 / 4)^n := by
  rw [kernel, norm_div, norm_mul, norm_pow, χ_norm, mul_one, norm_pow,
    norm_ofNat, pow_mul, div_pow]

lemma norm_kernel_le (x : QZ) : ‖kernel n x‖ ≤ 1 := by
  rw [norm_kernel]
  exact pow_le_one₀ (by positivity)
    ((χ_bound x).trans (sub_le_self _ (by positivity)))

def freq (k : Fin (2*n+1)) : ℤ := k.val - n

lemma freq_bound (k : Fin (2*n+1)) : |freq n k| ≤ n := by
  unfold freq
  rw [abs_le]; omega

def weight (k : Fin (2*n+1)) : ℝ := (2*n).choose k / 4^n

lemma kernel_sum (x : QZ) :
    kernel n x = ∑ k : Fin (2*n+1), weight n k * χ ((freq n k : ZHat) • x) := by
  rw [kernel, add_pow, ← Fin.sum_univ_eq_sum_range, sum_mul, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [one_pow, weight, Int.cast_smul_eq_zsmul, freq, sub_eq_add_neg, add_smul,
    neg_smul, natCast_zsmul, natCast_zsmul, χ.map_add_eq_mul, χ.map_nsmul_eq_pow]
  push_cast
  ring

lemma χ_sum (f : ι → QZ) : χ (∑ i, f i) = ∏ i, χ (f i) := by
  have h := map_prod χ.toMonoidHom (fun i => Multiplicative.ofAdd (f i)) univ
  rw [← ofAdd_sum] at h
  exact h

def pol (x : ι → QZ) := ∏ i, kernel n (x i)

lemma pol_sum [DecidableEq ι] (x : ι → QZ) :
    pol n x = ∑ k : ι → Fin (2*n+1), (∏ i, weight n (k i) : ℝ) *
      χ (pair (fun i => freq n (k i)) x) := by
  simp_rw [pol, kernel_sum, Fintype.prod_sum, prod_mul_distrib, ← ofReal_prod, ← χ_sum]
  rfl

lemma pol_le {x : ι → QZ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : δ < ‖rep ∘ x‖) :
    ‖pol n x‖ ≤ (1 - δ^2) ^ n := by
  obtain ⟨i, hi⟩ : ∃ i, δ < ‖rep (x i)‖ := by
    simpa only [← not_le, ← not_forall, Function.comp_apply] using
      (pi_norm_le_iff_of_nonneg hδ).not.mp (not_le.mpr h)
  classical
  rw [pol, norm_prod, ← mul_prod_erase _ _ (mem_univ i)]
  refine (mul_le_of_le_one_right (norm_nonneg _)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_kernel_le n _))).trans ?_
  rw [norm_kernel]
  apply pow_le_pow_left₀ (by positivity)
  apply (χ_bound _).trans
  have : δ^2 ≤ (rep (x i) : ℝ)^2 := by
    rw [← sq_abs (rep (x i) : ℝ)]
    exact pow_le_pow_left₀ hδ hi.le _
  linarith [sq_nonneg δ]

def center : Fin (2*n+1) := ⟨n, by omega⟩

variable {n}

lemma center_bound (hn : 4 ≤ n) : 1 / (n:ℝ) ≤ weight n (center n) := by
  rw [weight, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact_mod_cast (Nat.four_pow_lt_mul_centralBinom n hn).le

lemma sum_nonneg (Δ : AddSubgroup (ι → QZ)) [Fintype Δ]
    (v : ι → ZHat) (y : ι → QZ)
    (h : (∀ x ∈ Δ, pair v x = 0) → pair v y = 0) :
    0 ≤ (∑ x : Δ, χ (pair v (x.val + -y))).re := by
  let ψ := χ.compAddMonoidHom ((pair v).comp Δ.subtype)
  simp only [map_add, AddChar.map_add_eq_mul, ← sum_mul]
  change 0 ≤ ((∑ x : Δ, ψ x) * _).re
  by_cases he : ψ = 1
  · have hy := h (fun x hx => χ_eq_one (show ψ (⟨x, hx⟩ : Δ) = 1 by rw [he]; rfl))
    rw [AddChar.sum_eq_card_of_eq_one he, map_neg, hy, neg_zero, AddChar.map_zero_eq_one,
      mul_one, natCast_re]
    positivity
  · rw [AddChar.sum_eq_zero_of_ne_one he, zero_mul, zero_re]

abbrev Box (ι : Type*) (n : ℕ) := ι → Fin (2*n+1)

def vec (k : Box ι n) (i : ι) : ℤ := freq n (k i)

lemma lower (Δ : AddSubgroup (ι → QZ)) [Fintype Δ] (hn : 4 ≤ n) (y : ι → QZ)
    (h : ∀ k : Box ι n, (∀ x ∈ Δ, pair (Int.cast ∘ vec k) x = 0) →
      pair (Int.cast ∘ vec k) y = 0) :
    (1 / (n:ℝ)) ^ Fintype.card ι * Fintype.card Δ ≤
      (∑ x : Δ, pol n (x.val + -y)).re := by
  classical
  simp_rw [pol_sum]
  rw [sum_comm, re_sum]
  simp_rw [← mul_sum, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  refine le_trans ?_ (single_le_sum (fun k _ => mul_nonneg ?_
    (sum_nonneg Δ _ _ (h k))) (mem_univ (fun _ => center n)))
  · have e (x : ι → QZ) : pair (Int.cast ∘ vec (fun _ => center n)) x = 0 := by
      simp [pair_apply, Function.comp_apply, vec, freq, center]
    simp only [prod_const, card_univ, e, AddChar.map_zero_eq_one,
      sum_const, nsmul_eq_mul, mul_one, natCast_re]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (center_bound hn) _)
      (by positivity)
  · exact prod_nonneg fun _ _ => by unfold weight; positivity

def Large (b D n : ℕ) : Prop :=
  4 ≤ n ∧ (n:ℚ)^b * (1 - (1 / (D:ℚ))^2)^n < 1

lemma large_iff (b D n : ℕ) :
    Large b D n ↔ 4 ≤ n ∧ (n:ℝ)^b * (1 - (1 / (D:ℝ))^2)^n < 1 := by
  rw [Large, ← Rat.cast_lt (K := ℝ)]
  push_cast
  rfl

lemma exists_large (b : ℕ) {D : ℕ} (hD : 0 < D) : ∃ n, Large b D n := by
  have h₁ : 0 < 1 / (D:ℝ) := by positivity
  have h₂ : 1 / (D:ℝ) ≤ 1 := one_div_le_one_div_of_le (by norm_num)
    (show 1 ≤ (D:ℝ) by exact_mod_cast hD) |>.trans (by norm_num)
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one b
    (sub_nonneg.mpr (pow_le_one₀ h₁.le h₂ (n := 2))) (sub_lt_self _ (by positivity))
  obtain ⟨n, hn⟩ := ((Filter.eventually_ge_atTop 4).and
    (ht.eventually (gt_mem_nhds zero_lt_one))).exists
  exact ⟨n, (large_iff ..).mpr hn⟩

lemma approx (Δ : AddSubgroup (ι → QZ)) [Finite Δ] {D : ℕ}
    (hn : Large (Fintype.card ι) D n) (y : ι → QZ)
    (h : ∀ k : Box ι n, (∀ x ∈ Δ, pair (Int.cast ∘ vec k) x = 0) →
      pair (Int.cast ∘ vec k) y = 0) :
    ∃ d : ι → ℚ, ‖d‖ ≤ 1 / (D:ℝ) ∧ y + QZ.mk ∘ d ∈ Δ := by
  by_contra! bad
  have hbad (x : Δ) : 1 / (D:ℝ) < ‖rep ∘ (x.val + -y)‖ := by
    apply lt_of_not_ge
    intro he
    apply bad _ he
    rw [show QZ.mk ∘ (rep ∘ (x.val + -y)) = x.val + -y from funext (fun _ => rep_mk _),
      add_comm, add_assoc, neg_add_cancel, add_zero]
    exact x.property
  obtain ⟨hn, hn'⟩ := (large_iff ..).mp hn
  rw [mul_comm, ← lt_div_iff₀ (by positivity), ← one_div_pow] at hn'
  let := Fintype.ofFinite Δ
  apply not_le.mpr (mul_lt_mul_of_pos_right hn' (by positivity : 0 < (Fintype.card Δ : ℝ)))
  refine ((lower Δ hn y h).trans (re_le_norm _)).trans ?_
  rw [mul_comm]
  simpa using norm_sum_le_of_le univ (fun (x : Δ) (_ : x ∈ univ) =>
    pol_le n (by positivity) (hbad x))

def cut (Δ : AddSubgroup (ι → QZ)) (m : ℕ+) :=
  Δ ⊓ (nsmulAddMonoidHom (α := ι → QZ) m.val).ker

omit [Fintype ι] in
lemma mem_cut (Δ : AddSubgroup (ι → QZ)) (m : ℕ+) (x : ι → QZ) :
    x ∈ cut Δ m ↔ x ∈ Δ ∧ m.val • x = 0 := Iff.rfl

instance (Δ : AddSubgroup (ι → QZ)) (m : ℕ+) : Finite (cut Δ m) :=
  Set.finite_coe_iff.mpr <| (Set.finite_range
    (fun x : ι → ZMod m => QZ.ofZMod m ∘ x)).subset (fun _ hx => QZ.exists_ofZMod_vec hx.2)

lemma exists_cut (Δ : AddSubgroup (ι → QZ)) (n : ℕ) :
    ∃ m, ∀ k : Box ι n, (∀ x ∈ cut Δ m, pair (Int.cast ∘ vec k) x = 0) →
      ∀ x ∈ Δ, pair (Int.cast ∘ vec k) x = 0 := by
  classical
  let P (k : Box ι n) := ∀ x ∈ Δ, pair (Int.cast ∘ vec k) x = 0
  have (k : {k // ¬P k}) : ∃ x ∈ Δ, pair (Int.cast ∘ vec k.val) x ≠ 0 := by
    by_contra! h; exact k.property h
  choose x hx hx' using this
  obtain ⟨m, hm⟩ := ZHat.common_level (fun k => QZ.torsion_vec (x k))
  exact ⟨m, fun k h => of_not_not (fun hk => hx' ⟨k, hk⟩ (h _ ⟨hx _, hm _⟩))⟩

end OAI.NumberTheory.Transcendence.MumfordTate.E.Duality

namespace OAI.NumberTheory.Transcendence.MumfordTate.E
open Matrix Groups Density

/-! ## Finite search tree

Search for a finite list of node labels containing the root and closed
under advancing to children. Branches split over frequencies up to a
bound. Existence of a finite list follows by dimension induction.

A label `p` contains a summand and a modulus. We show one can navigate
while preserving the property that the lower inclusion of (E-span)
holds at `p`. If the upper inclusion is not yet true, the Fourier and
density arguments find a branch, since otherwise:

* The low frequencies yield no obstruction to density.
* Thus the density test applies, forces stability of the current
  subspace, and shows we've finished after all.

The argument is existential; we need not compute a successful path to
generate the list of candidate orbit certificates.
-/

namespace Tree
open Duality

variable {T : Type} [DecidableEq T] [Fintype T]

abbrev Node (T : Type) [DecidableEq T] [Fintype T] := Summand T × ℕ

def root (T : Type) [DecidableEq T] [Fintype T] : Node T := (Summand.empty T, 1)

def extend (p : Node T) (v : T → ℤ) : Matrix T (Unit ⊕ T) ℤ :=
  Matrix.of fun i => Sum.elim (fun _ => v i) (p.1.proj i)

def Child (p : Node T) (v : T → ℤ) (q : Node T) : Prop :=
  ∃ d X, Summand.FullSpan (extend p v) q.1 d X ∧ q.2 = p.2 * d

lemma exists_child (p : Node T) (v : T → ℤ) : ∃ q, Child p v q :=
  let ⟨U, d, X, h⟩ := Summand.exists_fullSpan (extend p v)
  ⟨(U, p.2 * d), d, X, h, rfl⟩

def height (p : Node T) : ℕ := Fintype.card T - p.1.s.card

lemma Child.lt {p q : Node T} {v : T → ℤ} (h : Child p v q)
    (hv : v ∉ p.1.over ℤ) : height q < height p := by
  obtain ⟨d, X, h, -⟩ := h
  have hle : p.1.over ℤ ≤ q.1.over ℤ := by
    have hp : q.1.proj * p.1.proj = p.1.proj := Matrix.ext fun i j =>
      congrArg (fun M => M i (Sum.inr j)) h.upper
    intro x hx
    rw [Summand.mem_over, Summand.Mem] at hx ⊢
    rw [← hx, ← mul_mv, hp]
  have hlt : p.1.over ℚ < q.1.over ℚ := by
    rw [lt_iff_le_not_ge, Summand.over_le_iff, Summand.over_le_iff (R := ℚ)]
    exact ⟨hle, fun he => hv (he (h.col_mem (Sum.inl ())))⟩
  have hcard := Submodule.finrank_lt_finrank_of_lt hlt
  rw [Summand.finrank_over, Summand.finrank_over] at hcard
  exact Nat.sub_lt_sub_left (hcard.trans_le (Finset.card_le_univ _)) hcard

def test (e : T → ℤ) {n : ℕ} (k : Unit ⊕ Box T n) : T → ℤ :=
  Sum.elim (fun _ => e) vec k

def Branches (D : Summand T → ℕ) (e : T → ℤ) (l : List (Node T)) : Prop :=
  ∀ p ∈ l, ∃ n, Large (Fintype.card T) (D p.1.dual) n ∧
    ∀ k : Unit ⊕ Box T n, test e k ∉ p.1.over ℤ →
      ∃ q ∈ l, Child p (test e k) q

lemma exists_branches {D : Summand T → ℕ} (hD : ∀ U, 0 < D U) (e : T → ℤ) (p : Node T) :
    ∃ l, p ∈ l ∧ Branches D e l := by
  classical
  induction p using (measure height).wf.induction with
  | h p ih =>
    obtain ⟨n, hn⟩ := exists_large (Fintype.card T) (hD p.1.dual)
    let K := {k : Unit ⊕ Box T n // test e k ∉ p.1.over ℤ}
    choose q hq using fun k : K => exists_child p (test e k.val)
    choose l hl hb using fun k => ih (q k) ((hq k).lt k.property)
    let L := p :: Finset.univ.toList.flatMap l
    have sub (k : K) {r} (hr : r ∈ l k) : r ∈ L :=
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨k, by simp, hr⟩)
    refine ⟨L, List.mem_cons_self, fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with he|ht
    · subst r
      exact ⟨n, hn, fun k hk => ⟨_, sub ⟨k, hk⟩ (hl _), hq ⟨k, hk⟩⟩⟩
    · obtain ⟨k, -, hkr⟩ := List.mem_flatMap.mp ht
      obtain ⟨m, hm, hm'⟩ := hb k r hkr
      refine ⟨m, hm, fun v hv => ?_⟩
      obtain ⟨s, hs, hc⟩ := hm' v hv
      exact ⟨s, sub k hs, hc⟩

def Tracks (Λ : Submodule ZHat (T → ZHat)) (p : Node T) : Prop :=
  0 < p.2 ∧ ∀ x ∈ p.1.over ZHat, p.2 • x ∈ Λ

lemma track_root (Λ : Submodule ZHat (T → ZHat)) : Tracks Λ (root T) := by
  simp [Tracks, root]

lemma Tracks.child {Λ : Submodule ZHat (T → ZHat)}
    {p q : Node T} (hp : Tracks Λ p) {v : T → ℤ} (h : Child p v q)
    (hv : p.2 • (Int.cast ∘ v) ∈ Λ) : Tracks Λ q := by
  obtain ⟨d, X, h, he⟩ := h
  refine ⟨by rw [he]; exact Nat.mul_pos hp.1 h.d_pos, fun x hx => ?_⟩
  rw [he, mul_smul, ← Nat.cast_smul_eq_nsmul ZHat]
  refine h.smul_mem Λ _ (fun i => ?_) hx
  rw [Nat.cast_smul_eq_nsmul]
  cases i with
  | inl _ => exact hv
  | inr i => exact hp.2 _ (p.1.map_mem_over (Int.castRingHom ZHat) (p.1.proj_col_mem i))

abbrev rep (ρ : GQ →* GL T ZHat) (H : Subgroup GQ) := glDual.comp (ρ.comp H.subtype)

variable {ρ : GQ →* GL T ZHat} {H : Subgroup GQ} {e : T → ℤ}

lemma orth_stable {g : GQ} (hg : g ∈ H) {x : T → QZ}
    (hx : x ∈ orth (orbitSpan (rep ρ H) e)) :
    mv (ρ g).val x ∈ orth (orbitSpan (rep ρ H) e) := by
  intro v hv
  rw [pair_mv]
  apply hx
  have he : (rep ρ H ⟨g⁻¹, H.inv_mem hg⟩).val = (ρ g).valᵀ := by
    rw [rep, MonoidHom.comp_apply, glDual_val]
    change (ρ g⁻¹)⁻¹.valᵀ = _
    rw [map_inv, inv_inv]
  rw [← he]
  exact orbitSpan_stable _ hv

/-- From absence of short vectors, infer density of a suitable torsion family. -/
lemma Tracks.dense {p : Node T} (hp : Tracks (orbitSpan (rep ρ H) e) p) {D n : ℕ}
    (hn : Large (Fintype.card T) D n)
    (h : ∀ k : Box T n, p.2 • (Int.cast ∘ vec k) ∈ orbitSpan (rep ρ H) e →
      vec k ∈ p.1.over ℤ) :
    ∃ Δ, Family ρ H p.1.dual Δ ∧ Net p.1.dual Δ (1 / D) := by
  let Λ := orbitSpan (rep ρ H) e
  let A := (orth (Λ : Set (T → ZHat))).map (nsmulAddMonoidHom p.2)
  obtain ⟨m, hm⟩ := exists_cut A n
  refine ⟨cut A m, ⟨⟨m, m.pos, fun x hx => hx.2⟩, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, -⟩
    rw [mem_dual_tor]
    intro v hv
    change pair v (p.2 • x) = 0
    rw [pair_nsmul]
    exact hx _ (hp.2 _ hv)
  · intro g hg y hy
    obtain ⟨hyA, hym⟩ := (mem_cut ..).mp hy
    apply (mem_cut ..).mpr
    refine ⟨?_, by rw [← mv_nsmul, hym, mv_zero]⟩
    obtain ⟨x, hx, rfl⟩ := hyA
    exact ⟨_, orth_stable hg hx, (mv_nsmul ..).symm⟩
  · intro y hy
    refine Duality.approx _ hn y (fun k hk => ?_)
    apply (mem_dual_tor _ _).mp hy
    apply p.1.map_mem_over (Int.castRingHom ZHat)
    apply h
    refine mem_of_orth (U := Λ.toAddSubgroup) (isClosed_orbitSpan ..) (fun x hx => ?_)
    rw [← pair_nsmul]
    exact hm k hk _ ⟨x, hx, rfl⟩

lemma certify {a t B D : ℕ} (cfg : Config ρ H a t B D)
    {l : List (Node T)} (hl : root T ∈ l) (h : Branches (threshold a t B D) e l) :
    ∃ p ∈ l, OrbitCert (rep ρ H) e p.1 p.2 := by
  let Λ := orbitSpan (rep ρ H) e
  obtain ⟨p, ⟨hpl, hp⟩, hmin⟩ := (measure height).wf.has_min
    {p | p ∈ l ∧ Tracks Λ p} ⟨_, hl, track_root _⟩
  refine ⟨p, hpl, hp.1, fun x => hp.2 x, ?_⟩
  obtain ⟨n, hn, hc⟩ := h p hpl
  have step (k : Unit ⊕ Box T n) (hk : p.2 • (Int.cast ∘ test e k) ∈ Λ) :
      test e k ∈ p.1.over ℤ := by
    by_contra hv
    obtain ⟨q, hql, hq⟩ := hc k hv
    exact hmin q ⟨hql, hp.child hq hk⟩ (hq.lt hv)
  have he : e ∈ p.1.over ℤ := step (.inl ()) (nsmul_mem (int_mem_orbitSpan (rep ρ H) e) _)
  obtain ⟨Δ, hf, hnet⟩ := hp.dense hn (fun k => step (.inr k))
  have hs := (Density.test cfg hf hnet).dual
  rw [Summand.dual_dual] at hs
  exact orbitSpan_le (p.1.isClosed_over)
    (fun g => hs g.val g.property _ (p.1.map_mem_over (Int.castRingHom ZHat) he))

end Tree

lemma uniform_config (h : L.Arch.Claim) :
    ∃ a t, ∀ {T F : Type} [DecidableEq T] [Fintype T] [DecidableEq F] [Fintype F]
      {C : L.Core T F} {ρ : GQ →* GL T ZHat}, Continuous ρ → L.AllLevels C ρ →
      ∀ {H : Subgroup GQ}, IsOpen (H : Set GQ) → ∀ {B D : ℕ},
      C.Complexity B → H.index ≤ D → Config ρ H a t B D := by
  obtain ⟨a, t, -, hh⟩ := h
  exact ⟨a, t, fun {T F} _ _ _ _ {C ρ} hc hl {_} ho {B _} hb hd =>
    ⟨hc, ho, hd, fun _ => ⟨C.P, hh T F C ρ hl B hb⟩⟩⟩

theorem MeasuredMotion.assemblyStep (h : L.Arch.Claim) [L.ComplexityTheorem] :
    MeasuredMotion := by
  constructor
  intro T F _ _ _ _ C ρ hc hl H ho W hw
  obtain ⟨B, hb⟩ := L.ComplexityTheorem.finite C
  obtain ⟨a, t, hcfg⟩ := uniform_config h
  exact Density.moves (hcfg hc hl ho hb le_rfl) (fun hs => hw hs.matStable)

theorem MeasuredOrbit.assemblyStep (h : L.Arch.Claim) [L.ComplexityTheorem] :
    MeasuredOrbit := by
  intro T F _ _ _ _ C ρ hc hl H ho e
  obtain ⟨B, hb⟩ := L.ComplexityTheorem.finite C
  obtain ⟨a, t, hcfg⟩ := uniform_config h
  obtain ⟨l, hl₁, hl₂⟩ := Tree.exists_branches
    (threshold_pos a t B H.index) e (Tree.root T)
  obtain ⟨p, -, hp⟩ := Tree.certify (hcfg hc hl ho hb le_rfl) hl₁ hl₂
  exact ⟨_, _, hp⟩

end OAI.NumberTheory.Transcendence.MumfordTate.E

/-! ## General étale systems -/

namespace OAI.NumberTheory.Transcendence.MumfordTate.E
open Matrix Groups

variable {geo : GeoPred} {K : IntermediateField ℚ ℂ}

def opQ (K : IntermediateField ℚ ℂ) (z : Nat.Primes × GK K) : RI ⊥ :=
  RI.res (bot_le (a := K)) (.et z.1 z.2)

variable [NumberField K] {n : Type} [DecidableEq n] [Fintype n] {X : EtSys K n}

lemma EtGeo.descend (hc : GeoClosed geo) (hx : EtGeo geo K X) :
    ∃ (m : FI) (Y : Sys ⊥ m), geo ⊥ Y ∧ X.Subquotient (Y.restrict ⊤ (opQ K)) := by
  suffices EtGeo geo K ≤ (geo ⊥).Weaken ⊤ (opQ K) from this _ _ _ _ hx
  refine RSys.Pred.generate_le ?_ ((hc.tens ⊥).weaken ..)
  rintro _ _ _ _ ⟨Z, hz, rfl⟩
  obtain ⟨m, Y, hy, hs⟩ := hc.descend hz
  exact ⟨m, Y, hy, hs.restrict le_top (fun z : Nat.Primes × GK K => RI.et z.1 z.2)⟩

/-- Measure a twist of the descended dual; include the unit so the twisting
character itself is available as a subquotient. -/
lemma EtGeo.witness {t : Sys ⊥ Unit} (hc : GeoClosed geo)
    (hm : M.Measures geo t M.trivialAppend) (hx : EtGeo geo K X) :
    ∃ (T F : FI) (Z : Sys ⊥ T) (C : L.Core T F) (ρ : GQ →* GL T ZHat)
      (U : EtSys K Unit), M.Realizes Z C ρ ∧
      U.Subquotient (Z.restrict ⊤ (opQ K)) ∧
      X.Subquotient ((Z.restrict ⊤ (opQ K)).dual.lineTwist U) := by
  obtain ⟨m, Y, hy, hs⟩ := EtGeo.descend hc ((etGeo_tensorClosed geo K).dual hx)
  obtain ⟨d, T, F, t₁, t₂, f₁, f₂, Z, C, ρ, -, hr, -, hz⟩ :=
    (hm ⟨2, Nat.prime_two⟩ _ ((hc.tens ⊥).sum hy (hc.tens ⊥).unit)).exists
  let U := (t.linePow d).restrict ⊤ (opQ K)
  refine ⟨FI.of T, FI.of F, Z, C, ρ, U, hr, ?_, ?_⟩
  · have hu := ((Y.subquotient_sum_right _).tateTwist t d).trans hz
    rw [RSys.unit_tateTwist] at hu
    exact hu.restrict le_top _
  · have hy' := ((Y.subquotient_sum_left _).tateTwist t d).trans hz
    have h := ((hs.lineTwist U).trans (hy'.restrict le_top (opQ K))).dual.lineTwist U
    rw [RSys.dual_lineTwist, RSys.dual_dual, RSys.lineTwist_assoc,
      RSys.lineTwist_comm U.dual, RSys.lineTwist_dual_self, RSys.lineTwist_unit] at h
    exact h

lemma EtGeo.properties {t : Sys ⊥ Unit} (hc : GeoClosed geo)
    (hm : M.Measures geo t M.trivialAppend) (hx : EtGeo geo K X) :
    Integralizable X.T ∧ (MeasuredOrbit → ∀ σ : GK K →* GL n ZHat,
      (∀ p g, X.T (p, g) = realize σ p g) → OrbitIso σ) := by
  obtain ⟨T, F, Z, C, ρ, U, hr, hu, hs⟩ := EtGeo.witness hc hm hx
  let τ := ρ.comp (GK K).subtype
  have he p g : (Z.restrict ⊤ (opQ K)).T (p, g) = realize τ p g := hr.rho p _
  have hi := Integralizable.of_realize τ (hr.continuous.comp continuous_subtype_val) he
  have hui := hi.subquotient hu
  refine ⟨Integralizable.subquotient ?_ hs, ?_⟩
  · exact hi.dual.lineTwist hui
  · intro hm' σ hσ
    obtain ⟨A, B, heq⟩ := hs.exists_sandwich_T
    suffices Sandwich σ (glDual.comp τ) A B from this.orbitIso
      (hm' C ρ hr.continuous hr.levels (GK K) (isOpen_GK K))
    intro g
    obtain ⟨u, hu'⟩ := hui.line_unit g
    refine ⟨u, fun p => ?_⟩
    rw [← hσ, heq, RSys.lineTwist_T, gl_smul_val, hu', Matrix.mul_smul, Matrix.smul_mul,
      RSys.dual_T, he, realize_apply, ← map_glDual]
    rfl

theorem EtOrbitTheorem.assemblyStep (h : MeasuredOrbit) : EtOrbitTheorem := by
  intro geo t hc hm
  exact ⟨fun hx => (EtGeo.properties hc hm hx).1, fun hx => (EtGeo.properties hc hm hx).2 h⟩

end OAI.NumberTheory.Transcendence.MumfordTate.E
