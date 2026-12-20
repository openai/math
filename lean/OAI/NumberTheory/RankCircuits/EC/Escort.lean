module
public import OAI.NumberTheory.RankCircuits.EC.Read

/-!
# Paired escort (refill pencil)

Two low-price letters for the same gate label, with no common
base point locally.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job

open Real

variable {E : Env} (J : Job E)

private lemma lamp_lower {u : Z} (h : pr u ∈ J.main) (x : Grid J.d) (w : World) :
    w.loss (exp (E.height (pr u))) * E.rho w (x.val + (pr u - J.b)) ≤
      w.v (J.incl (J.lamp u x.val)) * J.coin w ^ 2 := by
  have t : IsOfFinAddOrder (x.val - J.b) := by
    rw [sub_eq_add_neg]; exact (torsion_of_grid x.prop).add J.b_tors.neg
  have hx : pr x.val.up ∈ J.main := by rw [pr_up]; exact J.grid_main x
  rw [lamp,J.incl_candle (J.main_full h) (J.main_full hx),map_div₀,E.v_psi,
    map_sub,pr_up,pr_up,show x.val + (pr u - J.b) = pr u + (x.val - J.b) by abel,
    E.logN_add_tors _ _ t,E.logN_level w (J.main_full h)]
  have m := J.psi_grid w (u := x.val.up) (z := -J.b.up) (by
    rw [map_neg,pr_up,pr_up]
    exact (grid _).add_mem (grid_mono (J.d_dvd.trans J.main_dvd) x.prop)
      ((grid _).neg_mem J.b_full_grid))
  mist +canonProp only [m,J.psi_guard_zero hx]

lemma ratio_lamp_div {x y} (hx : pr x ∈ J.main) (hy : pr y ∈ J.main) :
    J.Ratio 1 (x-y) fun p ↦ J.lamp x p.val / J.lamp y p.val := by
  refine ratio_of
    ((E.T.sec_psi (x-J.b.up)).adjust rfl (by abel : _ = (y-J.b.up)+(x-y)))
    (E.T.sec_psi _)
    (fun p ↦ div_ne_zero (J.lamp_ne hx (J.grid_main p)) (J.lamp_ne hy (J.grid_main p)))
    (fun p ↦ ?_)
  have h : pr p.val.up ∈ J.main := by rw [pr_up]; exact J.grid_main p
  rw [map_div₀,lamp,lamp,J.incl_candle (J.main_full hx) (J.main_full h),
    J.incl_candle (J.main_full hy) (J.main_full h),
    div_div_div_cancel_right₀ (J.psi_guard_zero h)]

theorem escort' (z) (hz : pr z ∈ E.level (16*J.d^3)) :
    ∃ a b : Grid J.d → J.K,
      J.Ratio 2 z a ∧ J.Ratio 2 z b ∧ J.Ratio 2 0 (fun p ↦ b p / a p) ∧
      ∀ x, J.Stamp (E.height (pr z)/2) (a x) ∧ J.Stamp (E.height (pr z)/2) (b x) ∧
        ∀ v : Place J.K, exp (-(J.postage (-(E.height (pr z)/2))) v) ≤
          max (v.abs (a x)) (v.abs (b x)) := by
  obtain ⟨P,hP⟩ := exists_order 2 (by decide)
  have pp : P ∈ grid 2 := by rw [mem_grid,←hP]; exact addOrderOf_nsmul_eq_zero _
  have pm : P ∈ grid J.mainN := grid_mono (dvd_mul_of_dvd_left (by decide) _) pp
  have pn : P ≠ 0 := by rintro rfl; simp at hP
  let u := Z.frac 2 z
  let s := u + P.up
  let t := u - P.up
  have hu : pr u ∈ J.main :=
    E.level_mono (show _ ∣ J.mainN from ⟨J.d,by rw [mainN]; ring⟩) (E.frac_level hz)
  have hs : pr s = pr u + P := by simp [s]
  have ht : pr t = pr s := by
    have e : -P = P := neg_eq_iff_add_eq_zero.mpr (by simpa [two_nsmul] using mem_grid.mp pp)
    simp [t,hs,sub_eq_add_neg,e]

  have sm : pr s ∈ J.main := hs ▸ J.main.add_mem hu (main_of_grid pm)
  have tm : pr t ∈ J.main := ht.symm ▸ sm
  have uu : u + u = z := by rw [←two_nsmul]; exact Z.nsmul_frac ..
  have st : s+t = z := (show s+t=u+u by unfold s t; abel).trans uu
  have eh : E.height (pr z) / 2 = E.height (pr u) + E.height (pr u) := by
    rw [←uu, map_add, E.height_quad.dbl]; ring
  have sh : E.height (pr s) = E.height (pr u) := by rw [hs,E.height_add_tors _ (torsion_of_grid pp)]
  refine ⟨_,_,uu ▸ ((J.lamp_ratio hu).mul (J.lamp_ratio hu)),
    st ▸ ((J.lamp_ratio sm).mul (J.lamp_ratio tm)), ?_, ?_⟩
  · have := (J.ratio_lamp_div sm hu).mul (J.ratio_lamp_div tm hu)
    rw [sub_add_sub_comm,uu,st,sub_self] at this
    simp_rw [div_mul_div_comm] at this
    exact this
  intro x
  have xg : x.val ∈ grid J.mainN := grid_mono J.d_dvd x.prop
  have qu := J.lamp_quote hu xg
  have qv := (J.lamp_quote sm xg).mul (J.lamp_quote tm xg)
  rw [ht,sh] at qv
  rw [eh]
  refine ⟨Quote.stamp (n := 3+3) (by rw [map_mul]; exact qu.mul qu),
    Quote.stamp (n := 3+3) (by rwa [map_mul]),?_⟩
  intro v
  let h := E.height (pr u)
  let w := J.world v
  have lt := J.lamp_lower tm x w
  have ls := J.lamp_lower sm x w
  rw [ht] at lt
  rw [sh,hs,show x.val + (pr u + P - J.b) = x.val + (pr u - J.b) + P by abel] at lt ls
  rw [← J.world_v, ← J.world_v, map_mul J.incl,map_mul J.incl]
  mist +canonProp only [lt,ls,J.lamp_lower hu x w, J.postage_coin (-(h+h)) v,
    J.rho_grid w (grid_mono J.main_dvd pm) pn]

theorem escort (z) (hz : pr z ∈ E.level (16*J.d^3)) :
    ∃ a b : Grid J.d → J.K,
      J.Ratio 2 z a ∧ J.Ratio 2 z b ∧
      ∀ x, J.Stamp (E.height (pr z)/2) (a x) ∧ J.Stamp (E.height (pr z)/2) (b x) ∧
        ∀ v : Place J.K, exp (-(J.postage (-(E.height (pr z)/2))) v) ≤
          max (v.abs (a x)) (v.abs (b x)) := by
  obtain ⟨a,b,ra,rb,_,h⟩ := J.escort' z hz
  exact ⟨a,b,ra,rb,h⟩

end OAI.NumberTheory.RankCircuits.EC.Job
