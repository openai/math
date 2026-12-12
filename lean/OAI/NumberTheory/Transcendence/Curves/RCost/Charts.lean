module

public import OAI.NumberTheory.Transcendence.Curves.RCost.Pair
public import OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralKit
public import OAI.NumberTheory.Transcendence.MumfordTate.L.TapeAlgebra
import OAI.NumberTheory.Transcendence.Curves.RCost.TaylorSplit
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# Charts at intermediate jet spaces

We pair primal sections against dual sections via the last coefficient of
the trace polynomial expanded around a center. The resulting transition
matrices between raw, primal and dual jet coordinates have high rank; we may
thus translate among them in long matrix products, up to small rank errors.
At the ends of each product we compare with the physical coordinates (sheets).

Here: the algebra leading to this construction. In particular the probes
are high-rank even at punctures using only that the frame weights are bounded
(cost in rank at most corresponding to one bounded-width jet block).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost
namespace Supply

open Polynomial MumfordTate.L MatrixApprox
open scoped Kronecker PowerSeries

local notation "ι" => algebraMap ℚ ℂ

variable {L : Line ℚ} {A : Cover L} {S P M I J : Type}

variable (F : A.Frame S)

def columns (u : I → P → A) : Matrix (S × P) I ℂ[X] :=
  Matrix.of fun j i => (vector F (u i) j).map ι

def rows (v : I → P → A) : Matrix I (S × P) ℂ[X] :=
  Matrix.of fun i j => (covector F (v i) j).map ι

abbrev Space (S P : Type) (n : ℕ) := Fin n × S × P

def source (n : ℕ) (u : I → P → A) : Matrix (Space S P n) I ℂ :=
  packPoly n (columns F u)

def target [Fintype S] [Fintype P] [DecidableEq S] [DecidableEq P]
    (n : ℕ) (z : ℂ) (v : I → P → A) : Matrix I (Space S P n) ℂ :=
  probe n (asSeries (move z (rows F v))) * (shiftMatrix n n z ⊗ₖ 1)

section Rank

variable [Fintype I] [Fintype J] {n m D : ℕ}

theorem rank_shift [DecidableEq J] (z : ℂ) (hle : n ≤ m) :
    (shiftMatrix n m z ⊗ₖ (1 : Matrix J J ℂ)).rank = Fintype.card (Fin n × J) := by
  refine le_antisymm (Matrix.rank_le_card_height _) ?_
  refine le_trans ?_ (Matrix.rank_mul_le_left _ (shiftMatrix m n (-z) ⊗ₖ (1 : Matrix J J ℂ)))
  rw [← Matrix.mul_kronecker_mul, shiftMatrix_mul_shiftMatrix _ hle, add_neg_cancel,
    shiftMatrix_zero, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.rank_one]

theorem rank_probe (n : ℕ) (B : Matrix I J ℂ⟦X⟧) :
    (probe n B).rank = (pack n B.transpose).rank := by
  rw [← Matrix.rank_transpose, probe_transpose]
  exact Matrix.rank_submatrix _ _ (Equiv.refl _)

theorem rank_pack_move (z : ℂ) (B : Matrix J I ℂ[X]) (h : ∀ j i, (B j i).degree < ↑(n+D)) :
    (packPoly (n+D) B).rank ≤ (packPoly n (move z B)).rank + D * Fintype.card J := by
  classical
  have h' := Matrix.rank_add_rank_le_rank_mul_add_card
    (shiftMatrix n (n+D) z ⊗ₖ (1 : Matrix J J ℂ)) (packPoly (n+D) B)
  rw [shiftMatrix_mul_packPoly _ _ B h, rank_shift _ (Nat.le_add_right ..)] at h'
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.add_mul] at h'
  omega

variable {ρ h : ℝ} {u v : I → P → A}

theorem rank_pack_map (hv : Spans ρ h n u)
    (g : (P → A) →ₗ[ℚ] (J → ℚ[X]))
    (hg : ∀ w, (∀ p, w p ∈ A.reg) → g w = 0 → w = 0)
    (d : ℕ) (hd : ∀ i j, (g (u i) j).degree < d) :
    (1-ρ)*Fintype.card I ≤
      ((packPoly d (Matrix.of fun j i => (g (u i) j).map ι)).rank : ℝ) := by
  refine le_trans (hv.rank g hg d hd) (le_of_eq ?_)
  rw [← Matrix.rank_map _ ι]
  congr 2
  ext
  simp [packPoly_apply]

theorem columns_degree (hu : Spans ρ h n u) (j i) : (columns F u j i).degree < n :=
  degree_map_le.trans_lt (degree_vector_lt F _ (hu.mem i) j)

theorem rows_degree (hv : Spans ρ h n v) (hw : ∀ s, F.wt s ≤ D) (i j) :
    (rows F v i j).degree < ↑(n+D) :=
  degree_map_le.trans_lt (degree_covector_lt F hw _ (hv.mem i) j)

variable [Fintype S] [Fintype P]

theorem rank_source (hu : Spans ρ h n u) :
    (1-ρ)*Fintype.card I ≤ ((source F n u).rank : ℝ) :=
  rank_pack_map hu (vectorLinear F) (fun _ hw => (vector_eq_zero_iff F hw).mp)
    n (fun i => degree_vector_lt F _ (hu.mem i))

variable [DecidableEq S] [DecidableEq P]

theorem rank_target (hv : Spans ρ h n v) (hw : ∀ s, F.wt s ≤ D) (z : ℂ) :
    (1-ρ)*Fintype.card I ≤ ((target F n z v).rank : ℝ) + D * Fintype.card (S × P) := by
  let B := (rows F v).transpose
  have h₀ : (1-ρ)*Fintype.card I ≤ ((packPoly (n+D) B).rank : ℝ) :=
    rank_pack_map hv (covectorLinear F) (fun _ hw => (covector_eq_zero_iff F hw).mp)
      (n+D) (fun i => degree_covector_lt F hw _ (hv.mem i))
  apply le_trans h₀
  norm_cast
  apply le_trans (rank_pack_move z B (fun j i => rows_degree F hv hw i j))
  apply Nat.add_le_add_right
  let R := probe n (asSeries (move z (rows F v)))
  have he : R.rank = (packPoly n (move z B)).rank := rank_probe ..
  rw [← he]
  apply Nat.le_of_add_le_add_right (b := Fintype.card (Space S P n))
  simpa only [rank_shift _ le_rfl] using! Matrix.rank_add_rank_le_rank_mul_add_card
    R (shiftMatrix n n z ⊗ₖ (1 : Matrix (S × P) (S × P) ℂ))

end Rank

section Across

variable [Fintype I] [Fintype J] [Fintype S] [Fintype P] {ρ h : ℝ} {n m : ℕ}
variable {v : I → P → A} {u : J → P → A}

theorem rows_columns (hv : Spans ρ h n v) (hu : Spans ρ h m u) (i j) :
    (rows F v * columns F u) i j = (pair (v i) (u j)).map ι := by
  rw [← covector_vector F _ _ (hv.reg i) (hu.reg j)]
  exact (map_sum (Polynomial.mapRingHom ι) _ _ |>.trans
    (Finset.sum_congr rfl fun _ _ => Polynomial.map_mul ..)).symm

variable [DecidableEq S] [DecidableEq P]

/-- Crossing a trim between any lengths: a simple pair coefficient.
We use this identity only for positive target length. -/
theorem target_trim_source (hv : Spans ρ h n v) (hu : Spans ρ h m u)
    (hn : 0 < n) (z : ℂ) (i j) :
    (target F n z v * (trim n m z ⊗ₖ (1 : Matrix (S × P) (S × P) ℂ)) * source F m u) i j =
      (taylor z ((pair (v i) (u j)).map ι)).coeff (n-1) := by
  rw [target, Matrix.mul_assoc _ _ (trim n m z ⊗ₖ _), ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, shiftMatrix_mul_trim, Matrix.mul_assoc,
    source, shiftMatrix_mul_packPoly _ _ _ (columns_degree F hu),
    packPoly, probe_mul_pack hn, ← asSeries_mul, ← move_mul,
    asSeries_apply, move_apply, rows_columns F hv hu, coeff_coe]

end Across

section Memory
variable (M) [DecidableEq M]

/-- Amplify by identity (pass-through memory). -/
abbrev amp (T : Matrix I J ℂ) := T ⊗ₖ (1 : Matrix M M ℂ)

@[simp] theorem amp_one [DecidableEq I] : amp M (1 : Matrix I I ℂ) = 1 :=
  Matrix.one_kronecker_one

theorem amp_mul {K : Type} [Fintype K] [Fintype M] (T : Matrix I K ℂ) (U : Matrix K J ℂ) :
    amp M (T*U) = amp M T * amp M U := by
  unfold amp; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem amp_sub (T U : Matrix I J ℂ) : amp M (T-U) = amp M T - amp M U := by
  ext; exact sub_mul ..

theorem amp_apply (T : Matrix I J ℂ) (i j) :
    amp M T i j = if i.2 = j.2 then T i.1 j.1 else 0 := by
  simp [amp, Matrix.one_apply]

end Memory

section Cusp

variable {P' M' : Type} [Fintype S] [Fintype P] [Fintype P']
variable {m n : ℕ} {ρ h : ℝ}
variable (v : I → P' → A) {u : J → P → A}

variable (f : Crossing S P M P' M' ℚ⟦X⟧)
local notation "σ" => PowerSeries.map ι

theorem rows_through_columns (i j b w) :
    (asSeries (rows F v) *
      (band (f.map σ) b w * asSeries (columns F u))) i j = σ (read F (v i) (u j) f b w) := by
  simp only [Matrix.mul_apply, asSeries_apply, read, map_sum, map_mul]
  simp [rows, columns, band]

variable [Fintype J] [DecidableEq S] [DecidableEq P']
  [DecidableEq M] [Fintype M] [DecidableEq M'] [Fintype M']

theorem target_conv_source (hu : Spans ρ h m u)
    (hn : 0 < n) (i j b w) :
    (amp M' (target F n 0 v) * layout (conv n m (f.map σ)) * amp M (source F m u))
      (i,b) (j,w) = ι (PowerSeries.coeff (n-1) (read F (v i) (u j) f b w)) := by
  suffices band (amp M' (target F n 0 v) * layout (conv n m (f.map σ)) *
    amp M (source F m u)) b w i j = _ from this
  rw [band_tensor_right, band_tensor_left, band_layout_conv, Matrix.mul_assoc,
    source, conv_mul_packPoly _ _ (columns_degree F hu),
    target, shiftMatrix_zero, Matrix.one_kronecker_one, Matrix.mul_one, move_zero,
    probe_mul_pack hn, rows_through_columns, PowerSeries.coeff_map]

end Cusp

theorem through_conv_sum {X Y M M' D : Type}
    [Fintype X] [Fintype Y] [Fintype M] [Fintype M'] [Fintype D] {n m : ℕ}
    (V : Matrix I ((Fin n × Y) × M') ℂ)
    (U : Matrix ((Fin m × X) × M) J ℂ)
    (c : D → ℂ) (g : D → Matrix (Y × M') (X × M) ℂ⟦X⟧) :
    V * layout (conv n m (∑ r, c r • g r)) * U =
      ∑ r, c r • (V * layout (conv n m (g r)) * U) := by
  have h : layout (conv n m (∑ r, c r • g r)) =
      ∑ r, c r • layout (conv n m (g r)) := by
    ext
    simp only [layout_apply, Matrix.sum_apply, Matrix.smul_apply, conv_sum, conv_smul]
  rw [h, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

section Physical

variable {x : ℂ} (e : S ≃ A.Fiber ι x)

def sheets (u : I → P → A) : Matrix (S × P) I ℂ⟦X⟧ :=
  Matrix.of fun j i => A.taylor (e j.1).1 (u i j.2)

abbrev bases [DecidableEq P] := sheetMatrix F e ⊗ₖ (1 : Matrix P P ℂ⟦X⟧)

variable [Fintype I] [Fintype S] [Fintype P] [DecidableEq P]
  {u v : I → P → A} {ρ h : ℝ} {n : ℕ}

theorem sheets_columns (hu : Spans ρ h n u) :
    bases F e * asSeries (move x (columns F u)) = sheets e u := by
  ext ⟨s,p⟩ i : 1
  simp only [bases, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_zero, mul_one,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    asSeries_apply, move_apply, columns, Matrix.of_apply, Cover.coe_taylor_map]
  exact eval_vector F (Cover.fiberTaylor (e s)) (u i) (hu.reg i) p

theorem sheets_rows (hv : Spans ρ h n v) (hx : L.d.eval₂ ι x ≠ 0) :
    asSeries (move x (rows F v)) = (sheets e v).transpose * bases F e := by
  ext i ⟨s,p⟩ : 1
  simp only [bases, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    asSeries_apply, move_apply, rows, Matrix.of_apply, Cover.coe_taylor_map]
  exact eval_covector F ((A.isSplitting hx).reindex e).taylor (v i) (hv.reg i) s p

variable [DecidableEq S]

theorem physical_eq (n : ℕ) :
    physical (P := P) F e n = conv n n (bases F e) * amp (S × P) (shiftMatrix n n x) := by
  have q : layout (conv n n (bases F e) * amp (S × P) (shiftMatrix n n x)) =
      amp P (sheetG F e n) := by
    rw [layout_mul, bases, layout_conv_tensor_one, amp, layout_tensor_one, sheetG, amp_mul]
  ext ⟨i,s,p⟩ ⟨j,t,r⟩
  exact Matrix.ext_iff.mpr q.symm ((i,s),p) ((j,t),r)

theorem physical_source (hu : Spans ρ h n u) :
    physical F e n * source F n u = pack n (sheets e u) := by
  rw [physical_eq, Matrix.mul_assoc, source, amp,
    shiftMatrix_mul_packPoly _ _ _ (columns_degree F hu), packPoly,
    conv_mul_pack le_rfl, sheets_columns F e hu]

theorem target_physical (hv : Spans ρ h n v) (hx : L.d.eval₂ ι x ≠ 0) :
    target F n x v = probe n (sheets e v).transpose * physical F e n := by
  rw [target, physical_eq, ← Matrix.mul_assoc, probe_mul_conv, sheets_rows F e hv hx]

end Physical

/-! ## Estimates

`a` a log bound on center data (radius too at the endpoint),
`h` the supplied log bound, `k` a common bound on h and a times jet length. -/

open Filter
open Real (exp exp_add exp_pos exp_nonneg exp_le_exp)
open Arith (gaussian)

structure Center (a : ℝ) (z : ℂ) : Prop where
  one : 1 ≤ a
  norm : ‖z‖ + 1 ≤ exp a
  den : ∃ b : ℕ, 0 < b ∧ b ≤ exp a ∧ (b:ℂ) * z ∈ gaussian

def Safe (L : Line ℚ) (a : ℝ) (x : ℂ) : Prop :=
  ∀ y : ℂ, ‖y - x‖ < exp (-a) → L.d.eval₂ ι y ≠ 0

variable {a h k ρ : ℝ} {z : ℂ}

theorem Center.zero (ha : 1 ≤ a) : Center a 0 := by
  have ha' : 0 ≤ a := zero_le_one.trans ha
  exact ⟨ha, by simpa, 1, Nat.one_pos, by simpa, by simp⟩

theorem eventually_center (hz : GQ z) : ∀ᶠ a in atTop, Center a z := by
  obtain ⟨b,hb,hz⟩ := hz
  filter_upwards [eventually_ge_atTop 1,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (‖z‖+1)),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (b:ℝ))]
    using fun _ ha hz' hb' => ⟨ha,hz',b,hb,hb',hz⟩

theorem eventually_safe (hz : L.d.eval₂ ι z ≠ 0) : ∀ᶠ a in atTop, Safe L a z := by
  rw [← eval_map] at hz
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp
    ((L.d.map ι).continuous.continuousAt.eventually_ne hz)
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hr)] with a ha
  intro y hy
  rw [← eval_map]
  exact he (by simpa only [dist_eq_norm] using hy.trans ha)

theorem Safe.good (h : Safe L a z) : L.d.eval₂ ι z ≠ 0 :=
  h z (by simpa only [sub_self, norm_zero] using exp_pos _)

variable {m n : ℕ}

section Estimates
variable [Cover.SpectralKit] [Fintype I] {u : I → P → A}

/-- Uniform pointwise bound over a unit disk around the center. -/
theorem growth (hu : Spans ρ h n u) (hz : Center a z) (hh : h ≤ k) (hn : n*a ≤ k)
    (i p) (q : A.Pt ι) (hq : ‖A.z q - z‖ ≤ 1) :
    ‖q (u i p)‖ ≤ exp (k+k) := by
  have hz' : max 1 ‖A.z q‖ ≤ exp a := max_le
    (Real.one_le_exp (zero_le_one.trans hz.one))
    (le_trans (by
      simpa [add_comm] using
        (norm_add_le (A.z q - z) z).trans (add_le_add_left hq ‖z‖)) hz.norm)
  have hw : u i p ∈ A.W n := A.W_mono (sub_le_self _ zero_le_one) (hu.mem i p)
  refine le_trans ((Cover.SpectralKit.complex A ι).growth hw q) ?_
  rw [exp_add]
  exact mul_le_mul ((Cover.spectral_le (exp_nonneg _) (hu.small i p)).trans
    (exp_le_exp.mpr hh)) ((pow_le_pow_left₀ (by positivity) hz' n).trans
    (by rw [← Real.exp_nat_mul]; exact exp_le_exp.mpr hn)) (by positivity) (exp_nonneg _)

variable (e : S ≃ A.Fiber ι z)

theorem coeff_sheets (hu : Spans ρ h n u) (hz : Center a z) (hs : Safe L a z)
    (hh : h ≤ k) (hn : n*a ≤ k) (j : Fin n) (p i) :
    ‖PowerSeries.coeff j (sheets e u p i)‖ ≤ exp (3*k) := by
  have ha := zero_le_one.trans hz.one
  have hr : exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have hj : (j.val:ℝ)*a ≤ k :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.isLt.le) ha).trans hn
  apply le_of_mul_le_mul_right _ (pow_pos (exp_pos (-a)) j.val)
  apply le_trans ((Cover.SpectralKit.diskComplex A ι (exp_pos _) hs).cauchy
    (exp_nonneg _) (fun q hq => growth hu hz hh hn i p.2 q (hq.le.trans hr)) (e p.1) j.val)
  rw [← Real.exp_nat_mul, ← exp_add, exp_le_exp]
  linarith only [hj]

section
variable [Fintype S] [Fintype P] [DecidableEq S] [DecidableEq P]

theorem small_source (hu : Spans ρ h n u) (hz : Center a z) (hs : Safe L a z)
    (hh : h ≤ k) (hn : n*a ≤ k) :
    MatSmall (3*k) (physical F e n * source F n u) := by
  rw [physical_source F e hu]
  exact fun j i => coeff_sheets e hu hz hs hh hn j.1 j.2 i

theorem small_target (hu : Spans ρ h n u) (hz : Center a z) (hs : Safe L a z)
    (hh : h ≤ k) (hn : n*a ≤ k) :
    ∃ W, target F n z u = W * physical F e n ∧ MatSmall (3*k) W :=
  ⟨_, target_physical F e hu hs.good,
    fun i j => coeff_sheets e hu hz hs hh hn j.1.rev j.2 i⟩

end

variable [Fintype J] [Fintype P]

theorem coeff_pair {v : J → P → A}
    (hv : Spans ρ h m v) (hu : Spans ρ h n u) (hz : Center a z)
    (hh : h ≤ k) (hm : m*a ≤ k) (hn : n*a ≤ k)
    (hP : Fintype.card P ≤ exp k) (hA : A.deg ≤ exp k) (j i l) :
    ‖(taylor z ((pair (v j) (u i)).map ι)).coeff l‖ ≤ exp (6*k) := by
  let r := ∑ p, v j p * u i p
  have hr : r ∈ A.reg :=
    A.reg.sum_mem fun p _ => A.reg.mul_mem (hv.reg j p) (hu.reg i p)
  have hs : A.spectralAt ι z 1 r ≤ exp (5*k) := by
    refine Cover.spectralAt_le (exp_nonneg _) fun q hq => ?_
    rw [show 5*k = k+((k+k)+(k+k)) by ring, exp_add, exp_add]
    apply le_trans _ (mul_le_mul_of_nonneg_right hP (by positivity))
    unfold r
    rw [map_sum]
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    apply norm_sum_le_of_le
    intro p _
    rw [map_mul, norm_mul]
    exact mul_le_mul (growth hv hz hh hm j p q hq) (growth hu hz hh hn i p q hq)
      (norm_nonneg _) (exp_nonneg _)

  rw [show 6*k = k+5*k by ring, exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right hA (exp_nonneg _))
  simpa only [pow_one, one_pow, mul_one] using!
    ((Cover.SpectralKit.complex A ι).testAt hr zero_lt_one (exp_nonneg _)).mp hs 1 l

end Estimates

/-! ## Denominators -/

structure CostDen (h : ℝ) (d : ℕ) : Prop where
  pos : 0 < d
  le : d ≤ exp h

structure Cost (h : ℝ) (d : ℕ) (x : ℂ) : Prop where
  clear : (d:ℂ) * x ∈ gaussian
  norm : ‖x‖ ≤ exp h

def Crude (h : ℝ) (X : Matrix I J ℂ) : Prop :=
  ∃ d, CostDen h d ∧ ∀ i j, Cost h d (X i j)

variable {b d : ℕ}

theorem CostDen.mono (hd : CostDen h d) (hle : h ≤ k) : CostDen k d :=
  ⟨hd.pos, hd.le.trans (exp_le_exp.mpr hle)⟩

theorem CostDen.nonneg (hd : CostDen h d) : 0 ≤ h :=
  Real.one_le_exp_iff.mp (le_trans (by exact_mod_cast hd.pos) hd.le)

theorem CostDen.mul (hd : CostDen h d) (hb : CostDen k b) : CostDen (h+k) (d*b) :=
  ⟨Nat.mul_pos hd.pos hb.pos, by
    rw [Nat.cast_mul, exp_add]
    exact mul_le_mul hd.le hb.le (by positivity) (exp_nonneg _)⟩

theorem CostDen.pow (hd : CostDen h d) (n : ℕ) : CostDen (n*h) (d^n) :=
  ⟨Nat.pow_pos hd.pos, by
    rw [Nat.cast_pow, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hd.le _⟩

theorem Cost.zero : Cost h d 0 := ⟨by simp, by simpa using exp_nonneg h⟩

theorem Cost.mono (hc : Cost h d z) (hle : h ≤ k) : Cost k d z :=
  ⟨hc.clear, hc.norm.trans (exp_le_exp.mpr hle)⟩

variable {X : Matrix I J ℂ}

theorem Crude.mono (hX : Crude h X) (hle : h ≤ k) : Crude k X := by
  obtain ⟨d,hd,hX⟩ := hX
  exact ⟨d, hd.mono hle, fun i j => (hX i j).mono hle⟩

theorem Crude.amp' (hX : Crude h X) (M : Type) [DecidableEq M] : Crude h (amp M X) := by
  obtain ⟨d,hd,hX⟩ := hX
  refine ⟨d, hd, fun i j => ?_⟩
  rw [amp_apply]
  split
  · exact hX _ _
  · exact Cost.zero

theorem clear_rat {q : ℚ} (hq : Cleared d q) : (d:ℂ) * ι q ∈ gaussian := by
  obtain ⟨l,hq⟩ := hq
  rw [← map_natCast ι, ← map_mul, hq, map_intCast]
  exact intCast_mem gaussian _

theorem clear_power (hz : (b:ℂ) * z ∈ gaussian) (hle : n ≤ m) :
    (b:ℂ)^m * z^n ∈ gaussian := by
  rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, ← mul_pow]
  exact gaussian.mul_mem (gaussian.pow_mem (natCast_mem gaussian _) _) (gaussian.pow_mem hz _)

theorem clear_coeff {p : ℚ[X]} (hp : p.degree < n) (hc : ∀ l, Cleared d (p.coeff l))
    (hz : (b:ℂ) * z ∈ gaussian) (l : ℕ) :
    ((d*b^n : ℕ):ℂ) * (taylor z (p.map ι)).coeff l ∈ gaussian := by
  have h := shiftMatrix_mulVec (l+1) z (p.map ι)
    (degree_map_le.trans_lt hp) (⟨l,Nat.lt_succ_self _⟩ : Fin (l+1))
  rw [← h, Matrix.mulVec, dotProduct, Finset.mul_sum, Nat.cast_mul, Nat.cast_pow]
  refine gaussian.sum_mem fun j _ => ?_
  rw [shiftMatrix, Matrix.of_apply, coeff_map]
  have h₁ := clear_power hz ((Nat.sub_le j.val l).trans j.isLt.le)
  have h₂ := clear_rat (hc j.val)
  have h₃ := natCast_mem gaussian (j.val.choose l)
  convert gaussian.mul_mem h₃ (gaussian.mul_mem h₁ h₂) using 1
  ring

section Applications
variable [Fintype S] [Fintype P] [Fintype I] [Fintype J]
  [DecidableEq S] [DecidableEq P] {v : I → P → A}

theorem crude_trim [Cover.SpectralKit]
    {u : J → P → A} (hv : Spans ρ h n v) (hu : Spans ρ h m u)
    (hz : Center a z) (hd : CostDen k d)
    (hh : h ≤ k) (hn : n*a ≤ k) (hm : m*a ≤ k)
    (hP : Fintype.card P ≤ exp k) (hA : A.deg ≤ exp k)
    (hc : ∀ i j l, Cleared d ((pair (v i) (u j)).coeff l))
    (hpos : I → 0 < n) :
    Crude (6*k) (target F n z v * amp (S × P) (trim n m z) * source F m u) := by
  obtain ⟨b,hb,hb',hz'⟩ := hz.den
  have Hb : CostDen a b := ⟨hb,hb'⟩
  refine ⟨d*b^(n+m), (hd.mul (Hb.pow _)).mono ?_, fun i j => ?_⟩
  · rw [Nat.cast_add, add_mul]
    linarith only [hd.nonneg, hn, hm]
  rw [amp, target_trim_source F hv hu (hpos i)]
  exact ⟨clear_coeff (degree_pair_lt F _ _ (hv.mem i) (hu.mem j)) (hc i j) hz' _,
    coeff_pair hv hu hz hh hn hm hP hA i j _⟩

omit [Fintype I] in
theorem cost_cusp {P' M' : Type} [Fintype P'] [DecidableEq M] [Fintype M]
    [DecidableEq M'] [Fintype M']
    {u : J → P' → A} (hu : Spans ρ h m u)
    (f : Crossing S P' M P M' ℚ⟦X⟧)
    (hpos : I → 0 < n)
    (hc : ∀ i j b w l, l < n →
      let q := PowerSeries.coeff l (read F (v i) (u j) f b w)
      Cleared d q ∧ ‖(q:ℂ)‖ ≤ exp h)
    (i j) :
    Cost h d ((amp M' (target F n 0 v) * layout (conv n m (f.map (PowerSeries.map ι))) *
      amp M (source F m u)) i j) := by
  rcases i with ⟨i,b⟩
  rcases j with ⟨j,w⟩
  rw [target_conv_source F v f hu (hpos i)]
  have h' := hc i j b w (n-1) (Nat.sub_lt (hpos i) Nat.one_pos)
  exact ⟨clear_rat h'.1, by rw [eq_ratCast]; exact h'.2⟩

end Applications

end Supply
end RCost
end OAI.NumberTheory.Transcendence.Curves
