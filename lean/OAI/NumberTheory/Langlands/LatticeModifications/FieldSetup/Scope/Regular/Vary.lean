module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Regular
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Normal

/-! # Variation of normalized solutions -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Regular

open Matrix Coil _root_.OAI.NumberTheory.Langlands.Witt

variable {p : Nat.Primes} {Z : Type} {r : Subring (Z → FrameC p)}
  (hr : UniformRing r)
  {t : ℝ} {u : Z → (FrameC p)ˣ}

include hr

lemma reciprocal (ht : 0 < t) (hu : ∀ z, near t (u z) 1)
    (hv : (fun z => (u z).val) ∈ r) :
    (fun z => ((u z)⁻¹).val) ∈ r := by
  let x z := (u z).val
  let y z := ((u z)⁻¹).val
  have h (n : ℕ) : ∃ f ∈ r, ∀ z, y z - f z ∈ Fr.ideal p (t + n * t) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,add_zero]
      refine ⟨1,r.one_mem,fun z => ?_⟩
      have := (near _).inv (hu z)
      rw [inv_one] at this
      exact this
    | succ n ih =>
      obtain ⟨f,hf,h⟩ := ih
      refine ⟨1 - (x - 1)*f,r.sub_mem r.one_mem (r.mul_mem (r.sub_mem hv r.one_mem) hf), ?_⟩
      intro z
      have e : x z * y z = 1 := Units.mul_inv _
      change y z - (1 - (x z - 1)*f z) ∈ _
      rw [show y z - (1 - _) = -((y z - f z) * (x z - 1)) by linear_combination e,
        Fr.ideal,Nat.cast_succ,add_mul,one_mul,← add_assoc,add_div]
      exact neg_mem (Frame.mul_mem_ideal (h z) (hu z))
  refine hr.closed _ fun d => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt (d / t)
  obtain ⟨f,hf,h⟩ := h n
  have hd : d ≤ t + n * t := by linarith [(div_lt_iff₀ ht).mp hn]
  exact ⟨f,hf,fun z => Frame.ideal_anti
    (div_le_div_of_nonneg_right hd (Digit.logP_pos _).le) (h z)⟩

lemma inverse_tally (hv : (fun z => (u z).val) ∈ r) (n : ℕ) :
    (fun z => ((tally (u z) n)⁻¹).val) ∈ r := by
  induction n with
  | zero => exact hr.const _
  | succ n ih =>
    simp only [tally,_root_.mul_inv_rev,← map_inv,factor,inv_div]
    exact r.mul_mem (r.mul_mem hv (hr.const _)) (hr.turn ih 1)

variable (ι : Type) [Fintype ι] [DecidableEq ι]

local notation "sc" => GeneralLinearGroup.scalar

lemma scalar (hv : (fun z => (u z).val) ∈ r)
    (hi : (fun z => ((u z)⁻¹).val) ∈ r)
    (he : ∀ z, Frame.red _ _ (u z).val = 1) :
    Regular r (fun z => sc ι (u z)) := by
  have h (v : Z → (FrameC p)ˣ) (hm : (fun z => (v z).val) ∈ r) (i j) :
      (fun z => (sc ι (v z)).val i j) ∈ r := by
    change (fun z => Matrix.scalar ι (v z).val i j) ∈ r
    simp only [Matrix.scalar_apply,diagonal_apply]
    split
    · exact hm
    · exact hr.const _
  refine ⟨h u hv, fun i j => ?_, fun z z' => ?_⟩
  · simp only [← map_inv]
    exact h _ hi _ _
  · rw [GeneralLinearGroup.map_scalar,GeneralLinearGroup.map_scalar]
    exact congrArg _ (Units.ext ((he z).trans (he z').symm))

variable (ht : 0 < t) (hu : ∀ z, Mist (u z) t) (hv : (fun z => (u z).val) ∈ r)
include ht hu hv

lemma tail :
    Regular r (fun z => sc ι (tail (u z))) := by
  have hi : (fun z => ((Coil.tail (u z))⁻¹).val) ∈ r := by
    refine hr.closed _ fun d => ?_
    have hp : 1 < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (d/t) hp
    exact ⟨_,inverse_tally hr hv n, fun z => near_mono ((near _).inv
      (tail_tally (hu z) ht n)) ((div_lt_iff₀ ht).mp hn).le⟩
  refine scalar hr ι ?_ hi (fun z => (tail_normal (hu z) ht).red)
  simpa only [inv_inv] using reciprocal hr ht (fun z => by
    simpa only [inv_one] using (near _).inv (tail_near (hu z) ht)) hi


public lemma single (a b : ℝ) :
    Regular r (fun z => sc ι (single (u z) a b)) := by
  simp only [Coil.single,div_eq_mul_inv, load,map_mul]
  refine ((const hr _).mul ?_).mul (const hr _)
  have h := twist hr (tail hr ι ht hu hv) (after p a b)
  simp only [Coil.twist,GeneralLinearGroup.map_scalar] at h
  exact h

omit ht hu hv in
public lemma prod {J : Type} {w : J → Z → (FrameC p)ˣ}
    (hw : ∀ j, Regular r (fun z => sc ι (w j z))) (s : Finset J) :
    Regular r (fun z => sc ι (∏ j ∈ s, w j z)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact const hr _
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj,map_mul]
    exact (hw j).mul ih

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Regular
