module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Wire
public import OAI.NumberTheory.RankCircuits.LT.Arch.Band

/-!
# Computing real and complex trace moments
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

namespace Prism

def realMark (g : GL2 ℝ) : ℝ × ℝ := (g.a+g.d,det g)

@[fun_prop] lemma realMark_cont : Continuous realMark := by unfold realMark; fun_prop

lemma real_moment (m n : ℕ) (l : List Knob) (ne : l ≠ []) :
    ((l.map Knob.real).prod.push realMark) (stripe m n) =
      (l.map (prismValue (rayWeight m n))).prod := by
  let s := if Even n then day else night
  let δ (g : GL2 ℝ) := (((det g:ℝ):ℂ))^m
  let M (i : Index n) g := δ g * mono i g.c g.d
  let C (i j : Index n) g := δ g * grid i j g.a g.b g.c g.d
  let p : Index n := ⟨n/2,by omega⟩
  let wire (i : Index n) := grid i p Complex.I (-Complex.I) 1 1
  have trace (g) : stripe m n (realMark g) = ∑ i, C i i g := by
    let G := GL2.map Complex.ofRealHom g
    have e : color n (g.a+g.d) ((det g:ℝ):ℂ) = ∑ i : Index n, grid i i g.a g.b g.c g.d := by
      simpa [G,cell] using color_trace G n
    simp only [stripe,realMark,Complex.ofReal_add,e,Finset.mul_sum,C,δ]
  rw [Amp.push_apply _ realMark_cont (stripe_cont _ _), funext trace]
  have cM (i) : Continuous (M i) := by unfold M mono δ; fun_prop
  refine wire_trace s Knob.real _ id M C wire cM (by intros; unfold C δ; fun_prop)
    ?_ ?_ ?_ ?_ (fun _ => rfl) ?_ l ne
  · intro x y e
    exact eq_of_powers (fun t => by
      simpa [M,δ,mono_one] using e (lower t) (pos_real.mpr (by simp)))
  · intro j x g
    simp only [M,C,δ,mul_c,mul_d,map_mul,Units.val_mul,Complex.ofReal_mul,Complex.ofReal_add,mul_pow]
    rw [grid_eq,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · intro i z t u g
    simp only [M,δ,rayWeight,mul_c,mul_d,map_mul,tri_c,tri_d,zero_mul,zero_add,tri_det,
      Units.val_mul,val_real_ray,Complex.ofReal_mul,mul_pow,mono_scale]
    ring
  · intro k
    simp only [wire,M,δ,rots_real_det k.2,Units.val_one,Complex.ofReal_one,one_pow,one_mul]
    rw [← grid_eq,mul_one]
    have inv := letter_conj k.2
    have e : ((k:GL2 ℝ).c : ℂ) * (-Complex.I) + (k:GL2 ℝ).d = (letter k)⁻¹ := by
      simpa [letter] using inv
    rw [e]
    change letter k ^ (n/2) * (letter k)⁻¹ ^ (n - n/2) = _
    have := letter_ne k
    unfold s
    split
    · rename_i h
      rw [day_χ, show n-n/2=n/2 by obtain ⟨_,_⟩ := h; omega,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ this)]
    · rename_i h
      rw [night_χ, show n-n/2=n/2+1 by obtain ⟨_,_⟩ := Nat.not_even_iff_odd.mp h; omega,
        pow_succ,inv_pow, ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ this),one_mul]
  · intro h i
    funext x
    have sign g : M i (x * (g * scalar (-1))) = (-1)^n * M i (x*g) := by
      rw [← mul_assoc]
      generalize x*g = y
      simpa [M,δ,mul_left_comm] using congrArg (δ y * ·) (mono_scale i (-1) y.c y.d)
    have c : Continuous (fun g => M i (x*g)) := (cM _).comp (by fun_prop)
    unfold s
    split
    · rename_i e
      exact h.real_eval_even c (fun g => by simpa only [e.neg_one_pow,one_mul] using sign g)
    · rename_i e
      exact h.real_eval_odd c (fun g => by
        simpa only [(Nat.not_even_iff_odd.mp e).neg_one_pow,neg_one_mul] using sign g)

def complexMark (g : GL2 ℂ) : ℝ × ℝ :=
  (((g*conjG g).a + (g*conjG g).d).re, ‖(det g:ℂ)‖^2)

@[fun_prop] lemma complexMark_cont : Continuous complexMark := by unfold complexMark; fun_prop

lemma mark_trace (g : GL2 ℂ) :
    ((complexMark g).1 : ℂ) = (g*conjG g).a + (g*conjG g).d := by
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]; simp [conjG]; ring

lemma mark_det (g : GL2 ℂ) :
    ((complexMark g).2 : ℂ) = det (g*conjG g) := by
  simp [complexMark,conjG,Complex.mul_conj,Complex.normSq_eq_norm_sq]

private def loom (n : ℕ) (i : Index n × Index n) : ℂ :=
  if i.2 = i.1 then (n.choose i.1 : ℂ) else 0

private lemma loom_eq (n : ℕ) (g : GL2 ℂ) :
    ∑ i, loom n i * (mono i.1 g.c g.d * mono i.2 (conjG g).c (conjG g).d) =
      (rowSize g : ℂ)^n := by
  unfold rowSize
  rw [Fintype.sum_prod_type, Complex.ofReal_add,add_pow, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [loom,mono,conjG, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,mul_pow]; ring
  · intro j _ h; simp [loom,h]
  · simp

lemma complex_moment (m n : ℕ) (l : List Knob) (ne : l ≠ []) :
    ((l.map Knob.complex).prod.push complexMark) (stripe m n) =
      (l.map (prismValue (rayWeight m n))).prod := by
  let δ (g : GL2 ℂ) := ((‖(det g:ℂ)‖^2:ℝ):ℂ)^m
  let M (i : Index n × Index n) g :=
    δ g * (mono i.1 g.c g.d * mono i.2 (conjG g).c (conjG g).d)
  let C (i j : Index n × Index n) g :=
    δ g * (cell i.1 j.1 g * cell i.2 j.2 (conjG g))
  have trace g : stripe m n (complexMark g) = ∑ i, C i.swap i g := by
    rw [stripe,mark_trace]
    change δ g * color n _ _ = _
    rw [mark_det,color_trace,Fintype.sum_prod_type]
    simp only [cell_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    rfl
  rw [Amp.push_apply _ complexMark_cont (stripe_cont _ _), funext trace]
  refine wire_trace sphere Knob.complex _ Prod.swap M C (loom n)
    (by intros; unfold M mono δ; fun_prop) (by intros; unfold C δ; fun_prop)
    ?_ ?_ ?_ ?_ ?_ (fun _ _ => rfl) l ne
  · intro x y e
    exact eq_of_pair_powers (fun t => by
      simpa [M,δ,conjG,mono_one] using e (lower t) (mem_pos_complex _))
  · intro j x g
    simp only [M,Fintype.sum_prod_type,map_mul]
    rw [cell_eq,cell_eq]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum,C,δ,map_mul,Units.val_mul,
      norm_mul,mul_pow,Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · intro i z t u g
    have e (x : ℝ) : Real.exp x = Real.exp (x/2) ^ 2 := by rw [sq,← Real.exp_add,add_halves]
    unfold M δ rayWeight
    rw [e (2*z), e (z-t/2)]
    simp only [conjG,map_mul,map_c,map_d,mul_c,mul_d,tri_c,tri_d,map_zero,conj_ray,
      zero_mul,zero_add,mono_scale,tri_det,Units.val_mul,norm_mul,norm_ray]
    simp only [val_ray,dim_complex,RCLike.ofReal_eq_complex_ofReal,mul_pow,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  · intro k
    have r : rowSize (k:GL2 ℂ) = 1 := by
      simpa [rowSize] using rowSize_mul_orth 1 k.2.1
    simpa [M,δ,orth_det k.2.1,r] using loom_eq n k
  · rintro ⟨i,j⟩
    by_cases h : i = j
    · subst i; rfl
    · simp [loom,h,Ne.symm h]

theorem match_color (l : List Knob) :
    (l.map Knob.complex).prod.push complexMark = (l.map Knob.real).prod.push realMark := by
  rcases eq_or_ne l [] with rfl | ne
  · simp only [List.map_nil,List.prod_nil]
    ext f hf
    rw [Amp.push_apply _ complexMark_cont hf, Amp.push_apply _ realMark_cont hf,
      Amp.one_apply (by fun_prop), Amp.one_apply (by fun_prop)]
    simp [realMark,complexMark]
  exact stripe_ext fun m n => (complex_moment m n l ne).trans (real_moment m n l ne).symm

end Prism
end Arch
end OAI.NumberTheory.RankCircuits.LT
