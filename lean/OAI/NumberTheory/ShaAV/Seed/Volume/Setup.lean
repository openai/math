module
public import OAI.NumberTheory.ShaAV.Seed.Volume.API
public import OAI.NumberTheory.ShaAV.Seed.SecCI

/-!
# Geometry and setup for the height bound

* We will fix constants `r` and `U` depending only on the variety.
* Here `r` is a uniform degree factor allowing interpolation.
* `U` is a sufficiently generous geometric constant that we can take
  `D = U d^g` as our determinant size budget, for an intersection
  defined in degree `d`.

We collect the consequences of our assumptions about this intersection.
-/

@[expose] public section
noncomputable section

namespace SAV.Volume

open OAI.NumberTheory.ShaFiniteness Real Module

variable [NNData]

structure Parameters (X : AV) where
  r : ℕ
  U : ℝ
  ci : CI.Bound X r
  hr : 1 + r ≤ U
  slack : asum (fun w => log (X.slack w)) ≤ U
  he : 4 * X.e ≤ U
  hg : X.g ≤ U
  coords : Fintype.card X.ι ≤ U
  dim (n l : ℕ) : 0 < n → 0 < l →
    (finrank ℂ (X.sec n (l + l * r)) : ℝ) ≤ U * ((n ^ 2 * l : ℕ) : ℝ) ^ X.g

lemma Parameters.one_le {X : AV} (p : Parameters X) : 1 ≤ p.U :=
  le_trans (le_add_of_nonneg_right (by positivity)) p.hr

structure Data (X : AV) extends Parameters X where
  F : Amb
  [nfF : NumberField F]
  A : Action F X
  K : Amb
  [nfK : NumberField K]
  le : F ≤ K
  modest : A.Modest
  smooth_iff (x) : A.Smooth x ↔ X.Rat alg x
  act : AutC → X → X
  act_eq (g : fixer F) : act g.val = A.act g
  n : ℕ
  l : ℕ
  H : ℝ
  f : Fin X.g → X → ℂ
  hn : 0 < n
  hl : 0 < l
  hH : 1 ≤ H
  sp : X.sec n l ≤ Submodule.span ℂ {g | X.SmallSec n l act K H g}
  hf (i) : X.SmallSec n l act K H (f i)
  tr : X.Transverse (n ^ 2 * l) (fun i => X.geo n l (f i))

namespace Data

attribute [instance] nfF nfK

variable {X : AV} (s : Data X)

def d : ℕ := s.n ^ 2 * s.l

def D : ℝ := s.U * (s.d : ℝ) ^ X.g

def B : Set (X → ℂ) :=
  {g | X.SmallSec s.n (s.l * s.r) s.act s.K (s.r * s.H) g}

lemma hd : 0 < s.d := mul_pos (pow_pos s.hn _) s.hl

lemma one_le_d : (1 : ℝ) ≤ s.d := by exact_mod_cast s.hd

lemma d_pow : (1 : ℝ) ≤ (s.d : ℝ) ^ X.g := one_le_pow₀ s.one_le_d

lemma U_pos : 0 < s.U := zero_lt_one.trans_le s.one_le

lemma U_le : s.U ≤ s.D := le_mul_of_one_le_right s.U_pos.le s.d_pow

lemma D_one : 1 ≤ s.D := s.one_le.trans s.U_le

lemma D_pos : 0 < s.D := s.U_pos.trans_le s.U_le

lemma log_D : log s.D ≤ s.U * (1 + log s.d) := by
  rw [D, log_mul s.U_pos.ne' (zero_lt_one.trans_le s.d_pow).ne',
    log_pow, mul_add, mul_one]
  exact add_le_add (log_le_self s.U_pos.le) (mul_le_mul_of_nonneg_right s.hg
    (log_nonneg s.one_le_d))

lemma sections (i) : s.f i ∈ X.sec s.n s.l := (s.hf i).mem

lemma cov {l h f} (hf : X.SmallSec s.n l s.act s.K h f)
    (g : fixer s.F) (hg : Fixes g.val s.K) (x : X) :
    f (s.A.act g x) = g.val (f x) := by
  rw [← s.act_eq]
  exact hf.cov _ hg x

lemma alg_value {l h f} (hf : X.SmallSec s.n l s.act s.K h f)
    {x} (hx : X.Rat alg x) : f x ∈ alg := by
  refine mem_iff_fixed.mpr fun g hg => ?_
  let g' : fixer s.F := ⟨g, hg.mono (le_alg _)⟩
  change g'.val (f x) = f x
  rw [← s.cov hf g' (hg.mono (le_alg _)), ((s.smooth_iff x).mpr hx).alg g' hg]

lemma orbit {x} (hx : x ∈ zeros s.f) : s.A.orbit s.K x ⊆ zeros s.f := by
  rintro _ ⟨g, hg, rfl⟩ i
  rw [s.cov (s.hf i) g hg, hx i, map_zero]

variable [X.Standard]

lemma finite : (zeros s.f).Finite :=
  CI.Bound.finite_sec s.ci s.hn s.hl s.sections s.tr

lemma smooth {x} (hx : x ∈ zeros s.f) : s.A.Smooth x :=
  s.modest.smooth (s.finite.subset (s.orbit hx))

lemma rat {x} (hx : x ∈ zeros s.f) : X.Rat alg x :=
  (s.smooth_iff x).mp (s.smooth hx)

section
variable [CI.Theory]

lemma card : (zeros s.f).ncard = X.e * s.d ^ X.g := by
  rw [← X.zeros_geo s.n s.l]
  exact CI.Theory.card X s.hd s.sections s.tr

lemma card_pos : 0 < (zeros s.f).ncard := by
  rw [s.card]
  exact mul_pos X.e_pos (pow_pos s.hd _)

lemma nonempty : (zeros s.f).Nonempty := (Set.ncard_pos s.finite).mp s.card_pos

lemma card_le : 4 * (zeros s.f).ncard ≤ s.D := by
  rw [s.card, Nat.cast_mul, Nat.cast_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right s.he (by positivity)

lemma D_le : s.D ≤ s.U * (zeros s.f).ncard := by
  rw [s.card, Nat.cast_mul, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast X.e_pos)) s.U_pos.le

end

variable [MetricKit] [X.Algebraic]

lemma span_B : X.sec s.n (s.l * s.r) ≤ Submodule.span ℂ s.B :=
  X.span_small_pow s.sp s.r

lemma interp : Submodule.span ℂ ((fun p (x : zeros s.f) => p x.val) '' s.B) = ⊤ :=
  CI.Bound.span_eval_sec s.ci s.hn s.hl s.sections s.tr (mul_comm ..).le s.span_B

end Data
end SAV.Volume
