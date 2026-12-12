module

public import OAI.NumberTheory.Transcendence.MixedTate.OverOne
public import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Velocity
import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Li
import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc
import OAI.NumberTheory.Transcendence.Fields.TopAuto
import OAI.NumberTheory.Transcendence.Fields.Kaehler
import Mathlib.Analysis.Fourier.ZMod

/-!
# Dirichlet values independence

We express L-values as Fourier sums of polylogarithms and then calculate
their velocities, reducing the algebraic independence theorem to linear
independence of characters.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Curves DirichletCharacter Groups
open scoped ComplexConjugate

namespace DLIndex

variable {N M : ℕ}

def gal (χ : DirichletCharacter ℂ N) : GQ →* ℂ where
  toFun σ := χ (modCyc N σ)
  map_one' := by rw [map_one,Units.val_one,map_one]
  map_mul' _ _ := by rw [map_mul,Units.val_mul,map_mul]

lemma gal_injective [NeZero N] : Function.Injective (@gal N) := by
  intro χ ψ h
  rw [MulChar.ext_iff,(Arith.Local.modCyc_surjective N).forall]
  exact DFunLike.congr_fun h

lemma gal_one : gal (1 : DirichletCharacter ℂ N) = 1 :=
  DFunLike.ext _ _ fun _ => MulChar.one_apply (Units.isUnit _)

lemma gal_lift [NeZero M] (χ : DirichletCharacter ℂ N) (h : N ∣ M) :
    gal (changeLevel h χ) = gal χ := by
  ext σ
  change (changeLevel _ _) _ = _
  rw [changeLevel_eq_cast_of_dvd, cast_modCyc h]
  rfl

lemma conductor_eq [NeZero N] [NeZero M] {χ : DirichletCharacter ℂ N}
    {ψ : DirichletCharacter ℂ M} (h : gal χ = gal ψ) :
    χ.conductor = ψ.conductor := by
  have h' : changeLevel (Nat.dvd_mul_right N M) χ = changeLevel (Nat.dvd_mul_left M N) ψ :=
    gal_injective (by rw [gal_lift, gal_lift, h])
  simpa only [conductor_changeLevel] using congrArg conductor h'

lemma eq_gal {i j : DLIndex} (e : i.n = j.n) (h : gal i.χ = gal j.χ) : i = j := by
  have eN := i.prim.symm.trans ((conductor_eq h).trans j.prim)
  rcases i with ⟨n,N,_,_,hn,_⟩
  rcases j with ⟨m,M,_,_,_,_⟩
  dsimp only at e h eN
  subst m M
  have : NeZero N := ⟨hn.ne'⟩
  cases gal_injective h
  rfl

section Fourier

open ZMod

/-- Sign convention to match Mathlib's dft. -/
def r (a : ZMod N) : ℂˣ :=
  Units.mk0 (tateChar N (-a)) (by exact_mod_cast tateChar_ne_zero (-a))

lemma r_mem (a : ZMod N) : (r a).val ∈ qbar := (tateChar N (-a)).property

variable [NeZero N]

lemma r_val (a : ZMod N) : (r a).val = stdAddChar (-a) := coe_tateChar (-a)

lemma r_order (a : ZMod N) : IsOfFinOrder (r a) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨N,NeZero.pos _, Units.ext ?_⟩
  change (tateChar N (-a) : ℂ)^N = 1
  exact_mod_cast tateChar_pow _

lemma r_norm (a : ZMod N) : ‖(r a : ℂ)‖ = 1 := by
  rw [r_val]
  simp

lemma r_conj (a : ZMod N) : conj (r a : ℂ) = r (-a) := by
  simp [r_val, AddChar.map_neg_eq_conj]

omit [NeZero N] in
lemma r_map {σ : GQ} {τ : GalC} (hτ : ∀ x : qbar, τ x = σ x) (a : ZMod N) :
    τ (r a) = r ((modCyc N σ).val * a) := by
  change τ (tateChar N _) = _
  rw [hτ,gal_tateChar,mul_neg]; rfl

variable (i : DLIndex)

def amp : ZMod i.N → ℂ := 𝓕⁻ i.χ

lemma amp_transform (b : ZMod i.N) (m : ℕ) :
    ∑ a, i.amp a * (r (b*a) : ℂ)^m = i.χ b * i.χ m := by
  have h : 𝓕 i.amp = i.χ := dft.apply_symm_apply _
  rw [← map_mul, ← h, dft_apply]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [r_val, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_neg,
    show (m : ZMod i.N) * (b*a) = a*(b*m) from by ring, smul_eq_mul, mul_comm]

public lemma dir_mem (χ : DirichletCharacter ℂ N) (a : ZMod N) : χ a ∈ qbar := by
  by_cases h : IsUnit a
  · obtain ⟨u,rfl⟩ := h
    apply IsIntegral.of_pow (orderOf_pos u)
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, map_one]
    exact isIntegral_one
  · rw [χ.map_nonunit h]
    exact qbar.zero_mem

lemma amp_mem (a : ZMod i.N) : i.amp a ∈ qbar := by
  rw [amp, invDFT_apply]
  refine qbar.mul_mem (qbar.inv_mem (qbar.natCast_mem _)) (sum_mem fun b _ => ?_)
  rw [← coe_tateChar]
  exact qbar.mul_mem (tateChar _ _).property (dir_mem ..)

lemma d_one : i.n - 1 + 1 = i.n := Nat.sub_add_cancel (Nat.le_of_lt i.two_le)

def li (a : ZMod i.N) : ℂ := pathLi (i.n - 1) (r a)

lemma li_sum (a : ZMod i.N) :
    HasSum (fun m : ℕ => (r a : ℂ)^m / (m : ℂ)^i.n) (i.li a) := by
  have := hasSum_pathLi (r_norm a).le (i.n - 1) (Nat.sub_pos_of_lt i.two_le)
  simpa only [li, d_one] using this

lemma li_conj (a : ZMod i.N) : conj (i.li a) = i.li (-a) :=
  (i.li_sum a).star.unique ((i.li_sum _).congr_fun (fun m => by simp [r_conj]))

lemma transform (b : ZMod i.N) :
    ∑ a, i.amp a * i.li (b*a) = i.χ b * i.val := by
  refine (hasSum_sum (fun a _ => (i.li_sum (b*a)).mul_left (i.amp a))).unique ?_
  refine (i.hasSum.mul_left (i.χ b)).congr_fun (fun m => ?_)
  simp only [← mul_div_assoc, ← Finset.sum_div, amp_transform]

lemma expansion : i.val = ∑ a, i.amp a * i.li a := by
  simpa only [map_one, one_mul] using (i.transform 1).symm

/-- Application to algebra membership. -/
public lemma val_mem (R : Subalgebra qbar ℂ)
    (h : ∀ ξ : ℂˣ, ξ.val ∈ qbar → IsOfFinOrder ξ → pathLi (i.n - 1) ξ ∈ R) :
    i.val ∈ R := by
  rw [i.expansion]
  exact sum_mem fun a _ => R.mul_mem (R.algebraMap_mem ⟨_,i.amp_mem a⟩)
    (h _ (r_mem a) (r_order a))

end Fourier

lemma velocity {k : ℕ} {V : GalC → CDer} (h : PolylogVelocity k V)
    {σ : GQ} {τ : GalC} (hτ : ∀ x : qbar, τ x = σ x)
    (i : DLIndex) :
    V τ i.val =
      if i.n = k then (4 * (i.n : ℂ) * i.val) * gal i.χ σ else 0 := by
  let b : ZMod i.N := modCyc i.N σ
  have f (a : ZMod i.N) :
      V τ (i.amp a * i.li a) =
        i.amp a * (if i.n = k then
          2 * (i.n : ℂ) * (i.li (b*a) - (-1 : ℂ)^i.n * i.li (-b*a)) else 0) := by
    rw [Derivation.leibniz, CDer.eq_zero_qbar _ (i.amp_mem _), smul_zero, add_zero,
      smul_eq_mul, neg_mul, ← li_conj]
    simp only [li, h.formula τ (i.n-1) (r_map hτ a) (r_mem a) (r_order a),
      ← Nat.cast_add_one, d_one, b]
  conv_lhs => rw [i.expansion, map_sum]
  simp only [f]
  split
  · have hc : (-1 : ℂ)^i.n * i.χ (-b) = -i.χ b := by
      rw [← neg_one_mul b, map_mul, i.parity, ← mul_assoc]
      conv_lhs => lhs; lhs; rw [← i.d_one, pow_succ']
      rw [mul_assoc (-1), ← mul_pow, neg_one_mul (-1:ℂ), neg_neg, one_pow, mul_one, neg_one_mul]
    calc
      _ = 2 * (i.n : ℂ) * ((∑ a, i.amp a * i.li (b*a)) -
          (-1 : ℂ)^i.n * (∑ a, i.amp a * i.li (-b*a))) := by
            simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun a _ => by ring)
      _ = _ := by
        rw [transform, transform, ← mul_assoc ((-1 : ℂ)^i.n), hc,
          show gal i.χ σ = i.χ b from rfl]
        ring
  · simp

lemma probe (h : PolylogVelocityTheorem) (i : DLIndex) :
    ∃ D : CDer, F1 ≤ D.constField ∧ (i.χ ≠ 1 → mzvField ≤ D.constField) ∧
      D i.val ≠ 0 ∧ ∀ j : DLIndex, j ≠ i → D j.val = 0 := by
  classical
  obtain ⟨V,hV⟩ := h i.n i.two_le
  choose e he using Fields.exists_extend_qbar
  let d : GQ → CDer := fun σ => V (e σ).toRingEquiv
  obtain ⟨L,hL⟩ := Fields.exists_linearMap (linearIndependent_monoidHom GQ ℂ)
    (fun χ => if χ = gal i.χ then (1:ℂ) else 0)
  let D := CDer.combine L d
  have val (j : DLIndex) :
      D j.val = if j = i then 4 * (j.n : ℂ) * j.val else 0 := by
    rw [CDer.combine_apply]
    have s (σ : GQ) := velocity hV (τ := (e σ).toRingEquiv) (he σ) j
    simp only [d,s]
    by_cases hn : j.n = i.n
    · simp only [ite_eq_left hn]
      change L ((_ : ℂ) • ⇑(gal j.χ)) = _
      rw [map_smul, hL, smul_eq_mul]
      by_cases hji : j = i
      · subst j; simp
      · rw [ite_eq_right (mt (eq_gal hn) hji), ite_eq_right hji, mul_zero]
    · simp only [ite_eq_right hn, ite_eq_right (show j ≠ i from mt (congrArg DLIndex.n) hn)]
      exact map_zero L
  refine ⟨D, ?_, ?_, ?_, fun j ne => (val j).trans (ite_eq_right ne)⟩
  · intro z hz
    have : (fun σ => d σ z) = 0 := funext (fun _ => hV.one _ hz)
    rw [CDer.mem_constField, CDer.combine_apply, this, map_zero]
  · intro hχ z hz
    have ne : 1 ≠ gal i.χ := fun e => hχ (gal_injective (e.symm.trans gal_one.symm))
    have hh (σ) : d σ z = d 1 z :=
      sub_eq_zero.mp (show (d σ - d 1) z = 0 from hV.mzv _ _ hz)
    have : (fun σ => d σ z) = d 1 z • ⇑(1 : GQ →* ℂ) :=
      funext fun σ => (hh σ).trans (mul_one _).symm
    rw [CDer.mem_constField, CDer.combine_apply, this, map_smul, hL, ite_eq_right ne, smul_zero]
  · have npos : i.n ≠ 0 := Nat.ne_zero_of_lt (show 1 < i.n from i.two_le)
    rw [val, ite_eq_left rfl]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast npos)) i.val_ne_zero

end DLIndex

public theorem DirichletOverOne.assemblyStep (h : PolylogVelocityTheorem) :
    DirichletOverOne := by
  constructor
  · refine CDer.algebraicIndependent_of_triangular DLIndex.n (fun i => ?_)
    obtain ⟨D,hD,-,a,b⟩ := DLIndex.probe h i
    exact ⟨_,hD,a,fun j ne _ => b j ne⟩
  · refine CDer.algebraicIndependent_of_triangular (fun i => i.1.n) (fun i => ?_)
    obtain ⟨D,hD,m,a,b⟩ := DLIndex.probe h i.1
    exact ⟨_,sup_le hD (m i.2),a,fun j ne _ => b j.1 (mt Subtype.ext ne)⟩

end OAI.NumberTheory.Transcendence.MixedTate
