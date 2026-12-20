module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Bright
public import OAI.NumberTheory.RankCircuits.XL.Analytic.FiberAPI

/-!
# Equivariance of the Weierstrass ratios

Integral coupled motion (automorphism of ℂ; finite-adelic matrix,
acting on columns with cyclotomic determinant).

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

section

variable {R : Type*} [CommRing R]

def spin (g : GL2 R) : (R × R) →+ (R × R) where
  toFun := column g
  map_zero' := by ext <;> simp [column]
  map_add' _ _ := by ext <;> simp [column] <;> ring

lemma spin_fst (g : GL2 R) (P) :
    (spin g P).1 = g.a * P.1 + g.b * P.2 := rfl

lemma spin_snd (g : GL2 R) (P) :
    (spin g P).2 = g.c * P.1 + g.d * P.2 := rfl

lemma spin_mul (g h : GL2 R) (P) : spin (g*h) P = spin g (spin h P) := by
  ext <;> simp [spin_fst, spin_snd] <;> ring

lemma spin_one (P : R × R) : spin 1 P = P := by
  ext <;> simp [spin_fst, spin_snd]

lemma spin_inv (g : GL2 R) (P) : spin g⁻¹ (spin g P) = P := by
  rw [← spin_mul, inv_mul_cancel, spin_one]

lemma spin_injective (g : GL2 R) : Function.Injective (spin g) :=
  Function.LeftInverse.injective (spin_inv g)

lemma spin_ne (g : GL2 R) {P} (h : P ≠ 0) : spin g P ≠ 0 :=
  by simpa only [map_zero] using (spin_injective g).ne h

end

variable {N : ℕ} {P Q R S : Col N}

lemma Apart.rotate (h : Apart P Q) (g) : Apart (spin g P) (spin g Q) where
  left := spin_ne g h.left
  right := spin_ne g h.right
  sum := by rw [← map_add]; exact spin_ne g h.sum
  diff := by rw [← map_sub]; exact spin_ne g h.diff

/-- Column matrix from coupled diagonal. -/
abbrev spoke (N : ℕ) [NeZero N] (σ : Gal(ℂ/ℚ)) :=
  GL2.diagA (cyc N σ.toRingEquiv)

lemma asRow_spoke [NeZero N] (σ) (P : Col N) :
    Matrix.vecMul (asRow P) (MCurve.diag (cyc N σ.toRingEquiv)) =
      asRow (spin (spoke N σ) P) := by
  apply row_ext
  · rw [diag_zero]
    simp [asRow, spin_snd, spoke]
  · rw [diag_one]
    simp [asRow, spin_fst, spoke, mul_comm]

open OAI.NumberTheory.Transcendence.MixedTate.Modular ModularForm UpperHalfPlane

lemma asRow_sg (γ : SG) (P : Col N) :
    Matrix.vecMul (asRow P) (red N γ⁻¹).val =
      asRow (spin (sg _ γ) P) := by
  apply row_ext <;> simp [asRow, spin_fst, spin_snd,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.adjugate_fin_two] <;> ring

variable [NeZero N]

lemma tx_slash (P : Col N) (γ : SG) :
    tx P ∣[(2 : ℤ)] γ⁻¹ = tx (spin (sg _ γ) P) :=
  (slash_torsion (Or.inl rfl) (asRow P) γ⁻¹).trans
    (congrArg (torsion 2) (asRow_sg γ P))

variable [Weighted]

lemma sg_ratio (γ : SG) (hP : P ≠ 0) (hQ : Q ≠ 0) (d : Apart R S) :
    sgAct γ (ratio P Q R S) =
      ratio (spin (sg _ γ) P) (spin (sg _ γ) Q) (spin (sg _ γ) R) (spin (sg _ γ) S) := by
  rw [ratio, sgAct_shape γ (works (weak_ratio hP hQ d)),
    show (0:ℤ) = 2-2 by decide, div_slash_SL2, ratio]
  simp only [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash, tx_slash]

lemma auto_tx (σ : Gal(ℂ/ℚ)) (hP : P ≠ 0) :
    MCurve.auto σ.toRingEquiv (expansion N (tx P)) =
      expansion N (tx (spin (spoke N σ) P)) := by
  rw [tx, auto_torsion _ (Or.inl rfl) (asRow_ne hP), asRow_spoke]
  rfl

lemma read_ratio (hP : P ≠ 0) (hQ : Q ≠ 0) (d : Apart R S) :
    Reads N (ratio P Q R S)
      ((expansion N (tx P) - expansion N (tx Q)) /
        (expansion N (tx R) - expansion N (tx S))) := by
  rw [← (((weak_tx hP).has.sub (weak_tx hQ).has).div
    ((weak_tx d.left).has.sub (weak_tx d.right).has)).eq]
  exact Reads.of_shape (weak_ratio hP hQ d)

lemma diag_ratio (σ) (hP : P ≠ 0) (hQ : Q ≠ 0) (d : Apart R S) :
    diagAct σ (ratio P Q R S) =
      ratio (spin (spoke N σ) P) (spin (spoke N σ) Q)
        (spin (spoke N σ) R) (spin (spoke N σ) S) := by
  apply ((read_ratio hP hQ d).diagonal σ).eq
  rw [map_div₀, map_sub, map_sub, auto_tx σ hP, auto_tx σ hQ, auto_tx σ d.left, auto_tx σ d.right]
  exact read_ratio (spin_ne _ hP) (spin_ne _ hQ) (d.rotate _)

lemma opposite_model (N : ℕ) [NeZero N] {a : CX} {k} (ha : a.ga = ig k) :
    ∃ γ, KA.res N k = spoke N a.base * sg _ γ ∧
      ∀ x ∈ full N, a • x = diagAct a.base (sgAct γ x) := by
  let d := KA.diagA (cyclC a.base)
  let b := Duo.diag cyclC a.base
  have e : (b⁻¹*a).base = 1 := by simp [b]
  have g : (b⁻¹*a).ga = ig (d⁻¹*k) := by simp [d, b, ha]
  have hd : KA.det (d⁻¹*k) = 1 := by
    rw [← dpos_ig, ← g, (b⁻¹*a).eqn, e, map_one]
  obtain ⟨γ,hγ⟩ := exists_sgK_res hd N
  refine ⟨γ, ?_, fun x hx => ?_⟩
  · rw [← res_sgK, hγ, map_mul, map_inv, KA.res_diagA, cyclC_res, spoke, mul_inv_cancel_left]
  · rw [← companion_diag, ← beam_sg hd hx hγ, ← g, ← companion_beam e, ← mul_smul,
      mul_inv_cancel_left]

/-- Column action by compact elements. -/
abbrev sail (k : KA) : Col N →+ Col N := spin (KA.res N k)

lemma smul_ratio {a : CX} {k} (ha : a.ga = ig k)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (d : Apart R S) :
    a • ratio P Q R S = ratio (sail k P) (sail k Q) (sail k R) (sail k S) := by
  obtain ⟨γ,h,e⟩ := opposite_model N ha
  rw [e _ (ratio_full hP hQ d), sg_ratio γ hP hQ d,
    diag_ratio _ (spin_ne _ hP) (spin_ne _ hQ) (d.rotate _)]
  simp only [sail, h, spin_mul]

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
