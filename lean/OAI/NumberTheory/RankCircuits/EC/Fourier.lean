module
public import OAI.NumberTheory.RankCircuits.EC.Zeta

/-!
# Zeta Fourier transform
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

namespace Theta

variable {T : Theta}

lemma Sec.diff_pull {d z f} (hf : T.Sec d z f) (n : ℕ) (x) :
    T.diff ((n:ℤ)^2*d) (n • z) (fun u ↦ f (n • u)) x =
      T.diff d z f (n • x) * n := by
  have e := T.trace_pull d z f n x
  simp only [natCast_zsmul,nsmul_eq_mul] at e
  rw [diff,e]
  have a := (hf.hol (n • x)).ana.differentiableAt.hasDerivAt.comp_of_eq 0
    ((hasDerivAt_id' (0:ℂ)).const_mul (n:ℂ)) (by simp)
  simpa [Function.comp_def,diff] using! a.deriv

variable (T) {n : ℕ} [NeZero n]

lemma fourier_zeta (k : Grid n) (hk : k ≠ 0) {v b} (hv : pr v = (k : Pt))
    (hb : pr (n • b) ≠ 0) :
    ∑ x : Grid n, Grid.chi n x k * T.zeta (pr b + x) =
      n * T.psi (n • b) v / (T.sigma (n • b) * T.sigma v) := by
  classical
  let c := fun x ↦ Grid.chi n x k
  have cs : ∑ x, c x = 0 := by
    rw [(Grid.perfect n).sum_col, ite_eq_right hk]
  let d := (n:ℤ)^2
  let f := fun u ↦ T.sigma (n • u)
  let r := fun x : Grid n ↦ T.residue d 0 f x

  let S := fun u ↦ ∑ x, c x * r x u
  let F := fun z ↦ S (Z.frac n z) * phase v z ^ 2
  have hp (x : Grid n) (u) (h : pr u + x = 0) : pr (n • u) = 0 := by
    rw [map_nsmul,eq_neg_of_add_eq_zero_left h,smul_neg,x.val_killed,neg_zero]
  have hf : T.Sec d 0 f := by simpa using! T.sec_sigma.pull_nat n
  have hs : T.Sec d 0 S :=
    (Mild.sum (s := Finset.univ) fun (x : Grid n) _ ↦ (hf.residue x
      (fun u h ↦ (T.sigma_eq_zero _).mpr (hp x u h))).const_mul (c x)).sec
      fun u ↦ by rw [←Finset.sum_mul,cs,zero_mul]
  have rr (x : Grid n) (u) :
      r x u = if pr u + x = 0 then T.diff 1 0 T.sigma (n • u) * n
        else T.sigma (n • u) * T.zeta (pr u + x) := by
    have h := T.sec_sigma.diff_pull n u
    rw [mul_one,smul_zero] at h
    rw [show r x u = _ from T.residue_eq d 0 f x u,
      show T.diff d 0 f u = _ from h]
  have hF : T.Sec 1 v F := by
    refine sec_of_pull (NeZero.ne n) ?_ ?_
    · intro l hl z
      let t : Grid n := ⟨pr (Z.frac n l), mem_grid.mpr (by rw [←map_nsmul,Z.nsmul_frac,hl])⟩
      have ct : c t = phase v l ^ 2 := by
        unfold c
        rw [Grid.chi_eq (z := Z.frac n l) rfl hv,pow_mul, ←phase.nsmul_right,Z.nsmul_frac]

      unfold F S
      rw [zpow_one,Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft t) _ _ fun x ↦ ?_
      rw [Equiv.coe_addLeft]
      have e : pr (Z.frac n (l+z)) + x = pr (Z.frac n z) + (↑(t+x) : Pt) := by
        rw [map_add,map_add]
        change (↑t : Pt) + _ + _ = _ + (↑t + ↑x)
        abel
      have hcx : c (t+x) = c t * c x := (Grid.chi n).add_left ..
      rw [hcx,ct,rr,rr,Z.nsmul_frac,Z.nsmul_frac,
        T.sigma_period hl,diff_period T.sec_sigma.per 0 hl,zpow_one,phase.add_right]
      simp only [e]
      split <;> ring
    · have a := hs.relabel (w := n • v) (by rw [map_nsmul,hv,k.val_killed,map_zero])
      rw [sub_zero] at a
      simpa [F,phase.nsmul_right,phase.nsmul_left] using! a

  obtain ⟨a,ea⟩ := hF.factor_one
  have zero : F 0 = n := by
    simp only [F,map_zero,Bichar.zero_right,one_pow,mul_one,S]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · rw [rr,ite_eq_left (by simp),smul_zero,diff,T.deriv_trace_sigma_zero.deriv]
      simp [c]
    · intro x _ ne
      have h : pr 0 + x ≠ 0 := by simpa using ne
      rw [rr,ite_eq_right h]
      simp
  rw [ea,psi_zero_right] at zero
  have e : S b = a * T.psi (n • b) v := by
    have h := ea (n • b)
    unfold F at h
    rw [Z.frac_nsmul,psi_swap,←mul_assoc] at h
    exact mul_right_cancel₀ (by simp) h
  have nv : T.sigma v ≠ 0 := by simp [hv,hk]
  rw [eq_div_iff (mul_ne_zero ((T.sigma_eq_zero _).not.mpr hb) nv),←mul_assoc]
  have h : (∑ x : Grid n, Grid.chi n x k * T.zeta (pr b + x)) * T.sigma (n • b) = S b := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [rr,ite_eq_right (mt (hp x b) hb)]
    unfold c; ring
  rw [h,e,mul_right_comm,zero]

end Theta
end OAI.NumberTheory.RankCircuits.EC
