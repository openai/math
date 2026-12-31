module

public import OAI.NumberTheory.Langlands.Rack.Defs
public import OAI.NumberTheory.Langlands.HasBound.Bounded
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Bounds and harmonicity of rank on words
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} {A B : Row C}

namespace HasBound

variable {tight : Bool} {S : LMS C tight} {x : Ω → S A} {y : Ω → S B}

lemma act (hx : HasBound x) (e : A.Iso B) :
    HasBound (fun t => S.act e (x t)) :=
  hx.afterLip (S.isometry_act e).lipschitzWith

lemma lmsMul (hx : HasBound x) (hy : HasBound y) :
    HasBound (fun t => S.mul (x t) (y t)) :=
  (hx.prodMk hy).afterLip (S.lipschitz_mul A B)

lemma lmsSum (hx : HasBound x) (a : A.Same B) (hy : HasBound y) :
    HasBound (fun t => S.sum a (x t) (y t)) :=
  (hx.prodMk hy).afterLip (S.lipschitz_sum a)

lemma of_lmsSum {a : A.Same B} (b : HasBound (fun t => S.sum a (x t) (y t))) :
    HasBound x ∧ HasBound y := by
  obtain ⟨r, h⟩ := b.dist_le (S.sum a 0 0)
  let c := a.sum.dim * r ^ 2
  have hd (t : Ω) : A.dim * dist (x t) 0 ^ 2 + B.dim * dist (y t) 0 ^ 2 ≤ c := by
    rw [← S.dist_sum_sq a]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (h t) _) a.sum.dim_pos.le
  constructor
  · refine of_dist_le (b := 0) (C := √(c / A.dim)) fun t => Real.le_sqrt_of_sq_le ?_
    exact (le_div_iff₀' A.dim_pos).mpr ((le_add_of_nonneg_right
      (mul_nonneg B.dim_pos.le (sq_nonneg _))).trans (hd t))
  · refine of_dist_le (b := 0) (C := √(c / B.dim)) fun t => Real.le_sqrt_of_sq_le ?_
    exact (le_div_iff₀' B.dim_pos).mpr ((le_add_of_nonneg_left
      (mul_nonneg A.dim_pos.le (sq_nonneg _))).trans (hd t))

end HasBound

namespace Rack

variable {J : JensenTest Ω} {S : LMS C} {g : Gens S Ω} {x : Ω → S A}

lemma Word.hasBound {H} (hx : Word H S g x) (hh : ∀ {h}, H h → HasBound h)
    (hg : ∀ {A} {x}, x ∈ g A → HasBound x) : HasBound x := by
  induction hx with
  | var hx => exact hg hx
  | const x => exact .const x
  | act e _ ih => exact ih.act e
  | sum a _ _ i j => exact i.lmsSum a j
  | mul _ _ i j => exact i.lmsMul j
  | shift h _ ih => exact ih.btShift (hh h)

lemma In.hasBound (hx : In J S g x) (hg : ∀ {A} {x}, x ∈ g A → HasBound x) :
    HasBound x := Word.hasBound hx J.bounded hg

lemma In.rank (hx : In J S g x)
    (hg : ∀ {A} {x}, x ∈ g A → J.source (fun t => rk (x t)) = rk (x J.center)) :
    J.source (fun t => rk (x t)) = rk (x J.center) := by
  induction hx with
  | var hx => exact hg hx
  | const x => exact Mean.const ..
  | act e _ ih => simpa only [S.rk_act] using ih
  | sum a _ _ i j =>
    apply mul_left_cancel₀ a.sum.dim_ne_zero
    rw [← J.source.const_mul]
    simp_rw [S.rk_sum]
    rw [Mean.add, Mean.const_mul, Mean.const_mul, i, j]
  | mul _ _ i j =>
    simp_rw [S.rk_mul]
    rw [Mean.add, i, j]
  | shift h _ ih =>
    simp_rw [rk_shift]
    rw [Mean.add, ih, Mean.const_mul, J.harmonic h]


lemma Joint.bounded_word (hg : Joint J S g) (hx : In J S g x) : HasBound x :=
  hx.hasBound hg.bounded

lemma Joint.rank_word (hg : Joint J S g) (hx : In J S g x) :
    J.source (fun t => rk (x t)) = rk (x J.center) :=
  hx.rank hg.rank

theorem Joint.on_words (hg : Joint J S g) :
    Joint J S (fun _ => {x | In J S g x}) where
  bounded := hg.bounded_word
  rank := hg.rank_word
  test hx := hg.test (hx.subst fun hy => hy)

end OAI.NumberTheory.Langlands.Rack
