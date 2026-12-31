module

import Mathlib.LinearAlgebra.Matrix.DotProduct
public import OAI.NumberTheory.Langlands.Reel.Hidden
import OAI.NumberTheory.Langlands.Reel.Tint

/-!
# Axis splitting with a bounded denominator

Over the finite words directly. Kill the fixed space (determinants in
each conjugacy class have uniform clearance); solving once costs the
denominator and comparing solutions costs it again.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel
open Matrix

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {D : Hub} {n m k d : ℕ} {τ : C.Tint D n}
  {Y : C.Hidden D n m} {p : Nat.Primes}

private abbrev Fs (C : Reel K) (p : Nat.Primes) (k) (f : C.A k) :=
  IsConj (C.label k (C.phi k p))⁻¹ f

lemma kick_mul (t : τ.Valid d) (y : Y.Valid τ) {f g : C.A k}
    (hf : C.dye k f = 1) (hg : C.dye k g = 1) :
    Y.kick τ k (f*g) = τ.V k f * Y.kick τ k g + Y.kick τ k f := by
  rw [Hidden.kick,y.recur _ _ _ hf hg,t.V_mul _ hf, Matrix.mul_assoc]
  unfold Hidden.kick
  rw [Matrix.mul_sub]
  abel


private lemma split_axis (t : τ.Valid d) (y : Y.Valid τ) (hp : p ∈ C.split)
    {a : D.W k} (h : ∀ f, Fs C p k f → (1 - τ.V k f).det ∣ a) :
    ∃ R : C.Pair D n m k, Y.Splits τ p (a*a) R := by
  let A f := 1 - τ.V k f
  let Kf := Y.kick τ k
  have dye f (hf : Fs C p k f) : C.dye k f = 1 := by
    obtain ⟨c,rfl⟩ := isConj_iff.mp hf
    simp [hp.2]
  have ex f : ∃ v, Fs C p k f → A f * v = a • Kf f := by
    by_cases hf : Fs C p k f
    · obtain ⟨b,hb⟩ := h f hf
      refine ⟨(A f).adjugate * (b • Kf f), fun _ => ?_⟩
      rw [← Matrix.mul_assoc,mul_adjugate,Matrix.smul_mul,Matrix.one_mul,smul_smul,hb]
    exact ⟨0, fun hf' => (hf hf').elim⟩
  choose v e using ex
  refine ⟨⟨fun f => (a*a) • Y.O k 1 - a • v f, fun f => a • v f⟩,
    fun f hf g hg => ?_⟩
  let u := g*f*g⁻¹
  change _ = a • v u + _ * ((a*a) • _ - a • v f)
  have hu : Fs C p k u := hf.trans (isConj_iff.mpr ⟨g,rfl⟩)
  have uf : u*g = g*f := by simp [u]
  have fac : A u * τ.V k g = τ.V k g * A f := by
    simp [A, sub_mul, mul_sub, ← t.V_mul k (dye u hu), ← t.V_mul k hg, uf]
  let w := τ.V k g * v f + a • Kf g
  have fw : A u * w = A u * v u := by
    dsimp only [w]
    rw [e _ hu,Matrix.mul_add,← Matrix.mul_assoc,fac,Matrix.mul_assoc,e _ hf,
      Matrix.mul_smul,Matrix.mul_smul,← smul_add]
    congr 1
    dsimp only [A,Kf]
    rw [Matrix.sub_mul, Matrix.one_mul,← add_sub_assoc,
      ← kick_mul t y hg (dye f hf),← uf,kick_mul t y (dye u hu) hg]
    abel
  have eq : a • w = a • v u := by
    obtain ⟨b,hb⟩ := h u hu
    have t := congrArg (fun x : Read D n m k => (A u).adjugate * x) fw
    simp only [← Matrix.mul_assoc,adjugate_mul,Matrix.smul_mul,Matrix.one_mul] at t
    change a = (A u).det * b at hb
    rw [hb, mul_comm, mul_smul,mul_smul,t]
  rw [← eq, Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul]
  dsimp only [w,Kf,Hidden.kick]
  rw [smul_add,smul_smul,smul_sub]
  abel

open scoped ComplexOrder in
lemma arch_ne (t : τ.Arch) (hw : τ.w ≠ 0) {x : ℝ} (hx : x ≠ 0)
    {l} (hl : C.paint l = 1) : (1 - τ.rep x l).det ≠ 0 := by
  intro he
  obtain ⟨v,n,h⟩ := exists_mulVec_eq_zero_iff.mpr he
  rw [Tint.rep, sub_mulVec, one_mulVec, smul_mulVec, sub_eq_zero] at h
  have u : (τ.T l)ᴴ * τ.T l = 1 := (t.unitary hl).1
  have s := congrArg (fun z => star z ⬝ᵥ z) h
  rw [star_smul, star_trivial (Real.exp _), smul_dotProduct, dotProduct_smul,
    star_mulVec,dotProduct_mulVec,vecMul_vecMul,u,vecMul_one,
    smul_smul,← Real.exp_add, add_halves] at s
  have ne := mt dotProduct_star_self_eq_zero.mp n
  have e := smul_left_injective ℝ ne (s.symm.trans (one_smul ℝ _).symm)
  rw [Real.exp_eq_one_iff] at e
  exact mul_ne_zero (by exact_mod_cast hw) hx e


private lemma clear_num (D : Hub) (z : ℂ) (nz : z ≠ 0) :
    ∃ a : ℕ, 0 < a ∧ ∀ r : D.R, D.active r = z → r ∣ (a : D.R) := by
  by_cases h : z ∈ Set.range D.active
  swap
  · exact ⟨1,by decide,fun r e => (h ⟨r,e⟩).elim⟩
  obtain ⟨r,rfl⟩ := h
  have nr : (r : D.E) ≠ 0 := fun e => nz (by rw [Hub.active_apply,e,map_zero])
  have pos := norm_pos_iff.mpr ((map_ne_zero D.ι).mpr nr)
  have little : ‖(D.ℓ.val : D.K)‖ < 1 := by
    rw [norm_resChar]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast D.ℓ.property.one_lt)
  obtain ⟨s,b⟩ := exists_pow_lt_of_lt_one pos little
  let a := D.ℓ.val ^ s
  have m : (a : D.E) / r ∈ D.R := by
    rw [Hub.mem_R,map_div₀,norm_div,map_natCast,div_le_one pos]
    simpa [a] using b.le
  refine ⟨a, pow_pos D.ℓ.property.pos _, fun w hw => ?_⟩
  rw [D.active_injective hw]
  exact ⟨⟨_,m⟩,Subtype.ext (by simp [mul_div_cancel₀ _ nr])⟩

lemma clearance (t : τ.Valid d) (hw : τ.w ≠ 0) (hp : p ∈ C.split) :
    ∃ a : ℕ, 0 < a ∧ ∀ k f, IsConj (C.label k (C.phi k p))⁻¹ f →
      (1 - τ.V k f).det ∣ (a : D.W k) := by
  let leg x := (x * C.phiBase p * x⁻¹)⁻¹
  let δ x := (1 - τ.rep (-logPrime p) (leg x)).det
  have m x : C.paint (leg x) = 1 := by simp [leg,hp.2]
  have eq x y (e : C.paint x = C.paint y) : δ x = δ y := by
    let z := x * y⁻¹
    have a : C.paint z = 1 := by simp [z,e]
    have b : leg x = z * (leg y * z⁻¹) := by simp [z,leg,mul_assoc]
    have c : τ.T z⁻¹ * τ.T z = 1 := by rw [← t.T_mul' _ a, inv_mul_cancel,t.T_one]
    dsimp only [δ,Tint.rep]
    rw [b,t.T_mul a,t.T_mul (m y),← Matrix.mul_smul, det_one_sub_mul_comm,
      Matrix.smul_mul,Matrix.mul_assoc,c,mul_one]
  choose l r using C.paint_surjective
  choose a pa dv using fun i => clear_num D (δ (l i))
    (arch_ne t.toArch hw (neg_ne_zero.mpr (logPrime_pos p).ne') (m _))
  classical
  let := Fintype.ofFinite C.mask.G
  let s := ∏ i, a i
  refine ⟨s,Finset.prod_pos (fun _ _ => pa _),fun k f hf => ?_⟩
  obtain ⟨c,rfl⟩ := isConj_iff.mp hf
  obtain ⟨g,rfl⟩ := C.label_surjective k c
  obtain ⟨P,rw',rw'',-⟩ := t.backward hp k g
  let i := C.paint (C.tr k g)
  have e : D.active (P.eval 1) = δ (l i) := by
    rw [eq _ (C.tr k g) (r i), ← Polynomial.eval₂_at_apply,
      ← Polynomial.eval_map, rw'', map_one, eval_charpoly]
    simp [δ,leg]
  have d : P.eval 1 ∣ (s : D.R) :=
    (dv i _ e).trans (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem a (Finset.mem_univ i)))
  have u := map_dvd (D.red k) d
  rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, rw',
    map_natCast,map_one,eval_charpoly] at u
  simpa [mul_assoc] using u

theorem splits_nonzero (t : τ.Valid d) (y : Y.Valid τ) (hw : τ.w ≠ 0) (hp : p ∈ C.split) :
    ∃ a : ℕ, 0 < a ∧ ∀ k, ∃ R : C.Pair D n m k, Y.Splits τ p a R := by
  obtain ⟨a,h,e⟩ := clearance t hw hp
  exact ⟨a*a, mul_pos h h, fun k => by rw [Nat.cast_mul]; exact split_axis t y hp (e k)⟩

end OAI.NumberTheory.Langlands.Reel
