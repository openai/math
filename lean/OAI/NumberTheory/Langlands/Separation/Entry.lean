module

public import OAI.NumberTheory.Langlands.Separation.Primitive
public import OAI.NumberTheory.Langlands.SeparatingFlags
import OAI.NumberTheory.Langlands.Score.ArrayMotion
import OAI.NumberTheory.Langlands.Score.NormalizedLaw
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# Rational requests from separation

We need only one rational test of small cost at a time; larger lists
follow separately by the mixing argument (`ListSeed`). As in P1
measurements, obtain it with shear matrices. Since here constants are
immaterial, two repeats suffice. Instead of computing the shear
displacement by ranks, we factor the desired matrix into three such
factors up to repeating and harmless symmetries, and use triangle inequality.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Separation

open Score

section
variable {I : Type}

local notation "M" => Matrix I I ℚ

private def sq (a b c d : M) : Matrix (Bool × I) (Bool × I) ℚ :=
  Matrix.of fun i j =>
    (if i.1 then (if j.1 then d else c) else (if j.1 then b else a)) i.2 j.2

private theorem sq_mul [Fintype I] (a b c d e f g h : M) :
    sq a b c d * sq e f g h = sq (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  cases i <;> cases j <;> rfl

variable [DecidableEq I]

private theorem sq_one : sq (I := I) 1 0 0 1 = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  cases i <;> cases j <;> simp [sq, Matrix.one_apply]

variable [Fintype I]

private def twist (a : M) : MatIso (Bool × I) (Bool × I) :=
  MatIso.ofInverse (sq (-a) 1 (-1) 0) (sq 0 (-1) 1 (-a))
    (by simp [sq_mul, sq_one]) (by simp [sq_mul, sq_one])

private theorem twist_mat (a : M) : (twist a).mat = sq (-a) 1 (-1) 0 := rfl

private theorem twist_mul (g : MatIso I I) :
    twist g.mat * twist g.symm.mat * twist g.mat =
      MatIso.blocksProd (fun b : Bool => if b then g.symm else g) := by
  apply MatIso.ext
  rw [MatIso.mat_mul, MatIso.mat_mul, twist_mat, twist_mat, sq_mul, sq_mul]
  simp [MatIso.mat_mul_mat_symm, MatIso.mat_symm_mul_mat]
  ext ⟨i,x⟩ ⟨j,y⟩
  cases i <;> cases j <;> simp [sq, MatIso.mat_blocksProd_apply]

private def dd (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) : MatIso Bool Bool :=
  MatIso.ofInverse (Matrix.diagonal (fun i => if i then b else a))
    (Matrix.diagonal (fun i => if i then b⁻¹ else a⁻¹))
    (by rw [Matrix.diagonal_mul_diagonal]; ext i j; cases i <;> cases j <;> simp [ha,hb])
    (by rw [Matrix.diagonal_mul_diagonal]; ext i j; cases i <;> cases j <;> simp [ha,hb])

private theorem dd_mat (a b : ℚ) (ha hb) :
    ((dd a b ha hb).kronecker (MatIso.refl I)).mat = sq (a • 1) 0 0 (b • 1) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  cases i <;> cases j <;> simp [dd, MatIso.ofInverse, sq, MatIso.mat_refl]

private theorem twist_integral (a : M) :
    ∃ b, (twist b).Unimod ∧ ∃ l r : MatIso Bool Bool,
      twist b = l.kronecker (MatIso.refl I) * twist a * r.kronecker (MatIso.refl I) := by
  let n : ℚ := a.den
  have hn : n ≠ 0 := by unfold n; exact_mod_cast a.den_ne_zero
  refine ⟨n • a, ?_, dd n 1 hn one_ne_zero, dd 1 n⁻¹ one_ne_zero (inv_ne_zero hn), ?_⟩
  · have hx i j : ∃ z : ℤ, (z : ℚ) = -(n * a i j) := by
      have h := (div_eq_iff hn).mp (a.num_div_den i j)
      exact ⟨-a.num i j, by rw [Int.cast_neg, h, mul_comm]⟩
    have p (x y : I) : ∃ z : ℤ, (z : ℚ) = (1 : M) x y :=
      ⟨if x = y then 1 else 0, by by_cases e : x = y <;> simp [Matrix.one_apply,e]⟩
    have q (x y : I) : ∃ z : ℤ, (z : ℚ) = (-1 : M) x y := by
      obtain ⟨z,h⟩ := p x y
      exact ⟨-z, by rw [Int.cast_neg, h]; rfl⟩
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩
      cases i <;> cases j
      · exact hx x y
      · exact p x y
      · exact q x y
      · exact ⟨0, Int.cast_zero⟩
    · rintro ⟨i,x⟩ ⟨j,y⟩
      cases i <;> cases j
      · exact ⟨0, Int.cast_zero⟩
      · exact q x y
      · exact p x y
      · exact hx x y
  · apply MatIso.ext
    rw [MatIso.mat_mul, MatIso.mat_mul, dd_mat, dd_mat, twist_mat, twist_mat,
      sq_mul, sq_mul]
    simp [smul_smul, hn]

end

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] [QLinear C]
  {I J : Type} [Fintype I] [Fintype J]

private theorem twist_test [DecidableEq I] (a : Matrix I I ℚ) :
    ∃ g : MatIso (Bool × I) (Bool × I), g.Unimod ∧
      ∀ {E : C} (F : Score (Sb (copies I E))),
        (F.replicate Bool).moved2 g = (F.replicate Bool).moved2 (twist a) := by
  obtain ⟨b,hb,l,r,he⟩ := twist_integral a
  refine ⟨_, hb, fun F => ?_⟩
  rw [he]
  exact moved2_of_fixed _ _ _ _
    (by rw [MatIso.kronecker_act_replicate, MatIso.refl_act])
    (by rw [MatIso.kronecker_act_replicate, MatIso.refl_act])

private theorem twist_bound [DecidableEq I] {E : C} {F : Score (Sb (copies I E))}
    (hf : F.L2) (g : MatIso I I) :
    F.moved2 g ≤
      (F.replicate Bool).moved2 (twist g.mat) * 2 +
      (F.replicate Bool).moved2 (twist g.symm.mat) := by
  let x := twist g.mat
  let y := twist g.symm.mat
  have h : F.moved2 g ≤ (F.replicate Bool).moved2 (x*y*x) := by
    apply le_of_sq_le_sq _ (moved2_nonneg ..)
    unfold x y
    rw [twist_mul, moved2_blocks hf, Fintype.sum_bool]
    simp
  refine h.trans ?_
  linarith [moved2_mul (hf.replicate Bool) (x*y) x, moved2_mul (hf.replicate Bool) x y]

variable [Nonempty J] {D : ℕ} {ε : ℝ}

private theorem request (e : Fin D ≃ I) [DecidableEq I] [DecidableEq J]
    (a : Matrix (J × I) (J × I) ℚ) :
    ∃ r : SepReq (Fin D), r.k = 2 * Nat.card J ∧ r.g.Unimod ∧
      ∀ {E : C} (F : Score (Sb (copies (Fin D) E))), r.disp F =
        (((F.reindex e).replicate J).replicate Bool).moved2 (twist a) := by
  obtain ⟨g,hg,hd⟩ := twist_test (C := C) a
  let d := (Fintype.equivFin (Bool × J)).symm
  let b := (d.prodCongr e).trans (Equiv.prodAssoc Bool J I)
  refine ⟨⟨_, Fintype.card_pos, g.pull b b⟩, ?_, hg.pull _ _, fun F => ?_⟩
  · simp
  · change moved2 _ (g.pull b b) = _
    rw [moved2_pull, ← hd]
    congr 1
    refine ext_array fun t x => ?_
    simp only [ge_reindex, ge_replicate, Sb.mem_reindex, Sb.mem_replicate]
    change (∀ k, bipro.tuple (fun i => x ((d k).1,(d k).2,e i)) ∈ F.ge t) ↔ _
    exact (d.surjective.forall (p := fun j =>
      bipro.tuple (fun i => x (j.1,j.2,e i)) ∈ F.ge t)).symm.trans Prod.forall

private theorem rational_request
    (h : SepAt C D ε) (hε : 0 < ε)
    (hD : 2 ≤ Real.log D) (hD' : 0 < D) (hI : Nat.card I = D)
    (hJ : Real.log (2 * Nat.card J) ≤ ε^2 * Real.log D)
    (g : MatIso (J × I) (J × I)) :
    ∃ E : C, 0 < len C E ∧
      ∃ F : Score (Sb (copies I E)),
        F.InRange (-1) 1 ∧ 1/200 ≤ F.switch ∧ (F.replicate J).moved2 g ≤ ε := by
  classical
  let e := (Fintype.equivFinOfCardEq (by simpa using hI : Fintype.card I = D)).symm
  obtain ⟨r,hr,hur,hdr⟩ := request (C := C) e g.mat
  obtain ⟨s,hs,hus,hds⟩ := request (C := C) e g.symm.mat
  obtain ⟨E,F,hE,hf,hsw,hd⟩ := h {r,s}
    (le_trans (by by_cases he : r = s <;> norm_num [he]) hD)
    (by simpa only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      using And.intro hur hus)
  have hd' t (ht : t ∈ ({r,s} : Finset _)) (hk : t.k = 2 * Nat.card J) :
      t.disp F ≤ 3 * ε := by
    refine (hd t ht).trans ?_
    rw [show 3 * ε = ε + 2 * ε from by ring]
    gcongr
    rw [Real.sqrt_le_iff, div_le_iff₀ (by linarith : 0 < Real.log D), hk, Nat.cast_mul, Nat.cast_ofNat]
    exact ⟨hε.le,hJ⟩
  refine ⟨E, by rw [hE]; positivity, (F.reindex e).scale (1/20), ?_, ?_, ?_⟩
  · have ht := (hf.reindex e).scale (by norm_num : (0:ℝ) ≤ 1/20)
    norm_num at ht
    exact ht
  · have hsw' : (F.reindex e).switch = F.switch := by
      rw [← MatIso.ofEquiv_act, MatIso.switch_act]
    rw [switch, replicate, tile_scale, tile_scale, nd2_scale _ _ (by positivity)]
    change _ ≤ _ * (F.reindex e).switch
    rw [hsw']
    linarith
  · rw [replicate, tile_scale, moved2_scale _ _ (by positivity)]
    have ht := twist_bound (((hf.reindex e).replicate J).l2) g
    rw [← hdr, ← hds] at ht
    change 1/20 * ((F.reindex e).replicate J).moved2 g ≤ ε
    linarith [hd' r (by simp) hr, hd' s (by simp) hs]

open Filter

/-- A non-uniform entry threshold. It may depend on C, and will be used only
on arbitrarily large bit lengths, possibly after passing to a subsequence.
The switch lower bound and repetition coefficient however are absolute. -/
public theorem entry_sep (h : Separating C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, WeakAt C (1/200) ε (ε^2/2) m := by
  have ht : Tendsto (fun m : ℕ => 2^m : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (h ε hε),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)).eventually
      (eventually_ge_atTop 2)]
    with m hm hm'
  intro k hk I J _ _ hI hJ g
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  have : Nonempty J := (Nat.card_pos_iff.mp (by rw [hJ]; positivity)).1
  refine rational_request hm hε hm' (by positivity) hI ?_ g
  rw [hJ, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    ← pow_succ', Real.log_pow, Real.log_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  push_cast
  have : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  linarith

end OAI.NumberTheory.Langlands.Separation
