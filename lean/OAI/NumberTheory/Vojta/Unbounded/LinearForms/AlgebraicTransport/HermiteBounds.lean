module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.HermiteMatrix
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Coefficients
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Composition
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Curves
import OAI.NumberTheory.ABC.Transport.HermiteLeakage
import OAI.NumberTheory.Transcendence.MatrixApprox.Basic
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Hermite transport estimates

Leakage uses WJ Hermite interpolation applied to the curve on reduced masks.
Our change-of-node matrix (after accounting for the scalar clearing denominators)
is precisely the WJ one at shift given by the base slot. WJ `Line` wants packets
along an integer-indexed curve and an integer shift; we apply it using an integer
representative of the entire Witt shift. The `HorizontalPacket.Supports` property in the new
setting supplies the lift data for this `Line` at all integer samples.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite

open Polynomial OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt Filter NumberField OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Transport.Hermite HorizontalPacket OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Transport (discrepancy)

variable {d s D m ν q : ℕ} [NeZero s] {a σ : ℝ}

/-- The numerical conditions needed for applying the leakage bound. -/
private structure Fits (d : ℕ) (a σ : ℝ) (q D m ν : ℕ) : Prop where
  σpos : 0 < σ
  small : σ ≤ a / (2 * (d : ℝ)^3)
  large : (d : ℝ)^3 ≤ σ * q
  many : (ν : ℝ) ≤ σ * q
  loss : D * (4 * (d : ℝ)^2 * q) ≤ (2 * (d : ℝ)^3 * σ / a) * (m * ν)

private lemma parameters_fit (hd : 2 ≤ d) (ha : 0 < a) (ha' : a ≤ 1 / 4)
    (hσ : 0 < σ) (hσ' : σ ≤ a / (2 * (d : ℝ)^3)) :
    ∀ᶠ q : ℕ in atTop, ∀ D : ℕ, Fits d a σ q D (nodes σ D) (copies σ q) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha1 : a ≤ 1 := ha'.trans (by norm_num)
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop hσ
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop ((d : ℝ)^3))] with q hq hq' D
  have hm : 2 * D / σ^2 ≤ nodes σ D := Nat.le_ceil _
  have hν : σ * q / 2 ≤ copies σ q := (Nat.div_two_lt_floor hq).le
  refine ⟨hσ, hσ', hq', Nat.floor_le (by positivity), ?_⟩
  calc
    _ = D * (2 * 2 * (d : ℝ)^2 * q) := by norm_num
    _ ≤ D * (2 * d * (d : ℝ)^2 * q) := by gcongr
    _ = (2 * (d : ℝ)^3 * σ / 1) * (2 * D / σ^2 * (σ * q / 2)) := by field_simp
    _ ≤ _ := by gcongr

variable {p : ℕ} [Fact p.Prime] {S : Shape d s}

private lemma leaks_smul {ι V : Type} [Fintype ι] {P : Packet V p} {x y : ι → V}
    {M : Matrix ι ι (ZMod p)} {ℓ : ℝ} (h : Leaks P x y M ℓ) (c : ZMod p) :
    Leaks P x y (c • M) ℓ := by
  unfold Leaks
  have e : discrepancy (P.F ∘ x) (P.F ∘ y) (c • M) =
      c • discrepancy (P.F ∘ x) (P.F ∘ y) M :=
    Matrix.ext fun _ _ => mul_assoc _ _ _
  rw [e]
  exact LowRank.smul h c

local notation "W₀" => W p s (ZMod p)

private lemma leakage (fit : Fits d a σ q D m ν)
    (P : Packet (Reduct d s p) p) (str : Supports S P a q) (large : m ≤ p)
    {g : G d (Polynomial W₀)} (curve : Horizontal S g D) (t : W₀) :
    Leaks P (fun j : Slot m ν => Unitriangular.map (evalRingHom (j.1.val : W₀)) g)
      (fun j => Unitriangular.map (evalRingHom (t + j.1.val)) g) (matrix (W.base t))
      (10 * (d : ℝ)^3 * σ / a) := by
  obtain ⟨B, hsub, hsize, hw⟩ := str.curve σ fit.σpos fit.small fit.large
  choose w wd we ws using hw g D curve 0
  let evalAt (z : ℤ) := Unitriangular.map (evalRingHom (z : W₀)) g
  let L : Line (ZMod p) P.V P.B ν (D * (4 * d^2 * q)) (4 * (d : ℝ)^3 * σ / a) :=
    { F := P.F ∘ evalAt
      π := P.π
      left_inv := fun _ => P.left_inv _
      plus := B ∘ evalAt
      sub := fun _ => hsub _
      size := fun _ => hsize _
      w := w
      degree := wd
      constantCoeff := fun b v => by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simpa only [Function.comp_apply, evalAt, Int.cast_zero, map_zero] using we b v
      samples := fun b z h lh => by
        simpa only [Function.comp_apply, evalAt, map_intCast] using ws b (z : W₀) h
          ((show (h : ℝ) + 1 ≤ ν by exact_mod_cast lh).trans fit.many) }
  have hinj : Function.Injective (fun j : Fin m => (j.val : ZMod p)) :=
    fun j k e => Fin.ext (CharP.natCast_injOn_Iio _ p
      (j.isLt.trans_le large) (k.isLt.trans_le large) e)
  obtain ⟨u, he⟩ := cast_surjective p s t
  change (u : W₀) = t at he
  subst t
  rw [map_intCast]
  suffices h : Leaks P (fun j : Slot m ν => evalAt j.1.val)
      (fun j => evalAt (u + j.1.val)) (matrix (u : ZMod p))
      (10 * (d : ℝ)^3 * σ / a) by
    simpa only [evalAt, Int.cast_natCast, Int.cast_add] using h
  refine (L.rank_bound m u hinj).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [show Fintype.card (Slot m ν) = m * ν by simp [Slot]]
  push_cast
  exact (add_le_add_right fit.loss _).trans (le_of_eq (by ring))

variable {K R : Type} [Field K] [CharZero K] [CommRing R] [Algebra (𝓞 K) R] {H : ℝ}

private lemma trip (fit : Fits d a σ q D m ν)
    (P : Families d s) (str : P.Strong S a q)
    {g : G d (Polynomial R)} (curve : Horizontal S g D)
    (t : R) (hH : 0 ≤ H) (x y : 𝓞 K) (hy : y ≠ 0)
    (he : algebraMap (𝓞 K) R y * t = algebraMap (𝓞 K) R x)
    (hxy : ∀ v : InfinitePlace K, v x ≤ Real.exp H ∧ v y ≤ Real.exp H) :
    Trip K P (fun j : Slot m ν => Unitriangular.map (evalRingHom (j.1.val : R)) g)
      (fun j => Unitriangular.map (evalRingHom (t + j.1.val)) g)
      (10 * m * ν * (Real.log (2 + m) + H)) (10 * (d : ℝ)^3 * σ / a) := by
  refine ⟨cleared x y, Good.mk' (det_cleared_ne x y hy) (row_cleared x y hH hxy) ?_⟩
  filter_upwards [eventually_ge_atTop m] with p hp _ φ k
  have hi : residue K φ y * W.base (φ t) = residue K φ x :=
    (_root_.map_mul (W.base.comp φ) _ _).symm.trans (congrArg _ he)
  rw [map_cleared, cleared_eq hi]
  apply leaks_smul
  simpa only [← eval_map_curve, map_natCast, _root_.map_add, _root_.map_mul, eval_C_matrix]
    using leakage fit _ (str p) hp ((curve.map φ).left k) (φ t)

public theorem interpolationBound : InterpolationBound := by
  intro d s _ S a σ hd ha ha' hσ hσ'
  filter_upwards [parameters_fit hd ha ha' hσ hσ'] with q hq
  rintro P str K _ _ R _ _ D g curve t H hH ⟨x, y, hy, he, hxy⟩
  refine ⟨trip (hq D) P str curve t hH x y hy he hxy, ?_⟩
  have back := trip (hq D) P str (curve.translate t) (-t) hH (-x) y hy
    (by rw [mul_neg, he, map_neg]) (fun v => by
      simpa [← v.norm_embedding_eq] using hxy v)
  simpa only [eval_taylor_curve, ← add_comm t, add_neg_cancel_left] using back

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
