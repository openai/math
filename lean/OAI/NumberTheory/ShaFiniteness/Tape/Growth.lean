module

public import OAI.NumberTheory.ShaFiniteness.Tape.OnSol

/-!
# Exact asymptotic section growth after constraints

A history imposes lattice conditions at finitely many places. These are independent
in the large-width limit by the usual scalar CRT separation. Apply the observation
machinery (`Observe.tendsto_tests`), reading individual images as cuts of reductions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Tape
open Filter Topology OAI.NumberTheory.HeckeWeil.AR Stage Stage.Obj Tower

variable {D : Script} {S : Square D} (t : Tape S)

open scoped Proof

omit t in
private theorem separation (S : Square D) {v u : AllVPlace D.K} (h : v ≠ u) (d : ℝ) :
    ∃ f : D.R, f.Good D.n ∧ f.Scalar ∧
      S.spot v.2 d * S.lowAct v.1 d f = S.spot v.2 d ∧
      S.spot u.2 d * S.lowAct u.1 d f = 0 := by
  obtain ⟨p,v⟩ := v
  obtain ⟨q,u⟩ := u
  dsimp only
  by_cases e : p = q
  · subst q
    exact ⟨_,D.spotGood v d,D.spotScalar v d,S.spot_sq v d,
      S.spot_zero u (D.spotGood v d) (D.spotElse v d (by rintro rfl; exact h rfl))⟩
  · obtain ⟨f,hf,hsc,hv,hu⟩ := S.low_separate e d d
    exact ⟨f,hf,hsc,by rw [hv,mul_one],by rw [hu,mul_zero]⟩

variable [t.HasCharts] [t.Register] [t.Low] (B : t.Hist)

def obs (v : AllVPlace D.K) : S.Observe where
  obj := (t.base v).window (t.lat B v)
  e := t.probe v (t.lat B v)
  pre := t.probe_prefix v (t.lat B v)
  mod := by
    intro f hf hsc a b hb
    rw [Obj.Hom.gc]
    intro x hx
    rw [mem_probe_ker] at hx
    rw [Obj.Hom.mem_comap,mem_probe_ker,t.put_send _ hf hb]
    exact t.sends_lat_scalar v hf hsc B hx

theorem obs_separates {v u} (h : v ≠ u) :
    (t.obs B v).Separates (t.obs B u) := by
  obtain ⟨d,hv,hu⟩ := (((t.base v).ev_down_le (t.lat B v)).and
    ((t.base u).ev_down_le (t.lat B u))).exists
  obtain ⟨f,hf,hsc,k,l⟩ := separation S h d
  refine Square.Observe.separates_scalar _ _ hf hsc (fun a b hb => ?_) (fun a b hb => ?_)
  · change (t.probe ..).comp _ = t.probe ..
    ext x
    rw [Obj.Hom.comp_apply,← t.trim_probe v hv,← t.trim_probe v hv,probe_base,probe_base]
    simp only [Obj.Hom.comp_apply]
    congr 1
    rw [win_eq_win,← Obj.Hom.comp_apply (S.low ..), S.low_send _ _ hf hb,Obj.Hom.comp_apply,
      ← Obj.Hom.mul_apply,k]
  · change (t.probe ..).comp _ = 0
    ext x
    rw [Obj.Hom.comp_apply,← t.trim_probe u hu,probe_base]
    simp only [Obj.Hom.comp_apply,Obj.Hom.zero_apply]
    rw [← map_zero (Lat.trim (le_refl (t.base u)) hu)]
    congr 1
    rw [← Obj.Hom.mem_ker,win_ker,Obj.Hom.mem_ker,← Obj.Hom.comp_apply (S.low ..),
      S.low_send _ _ hf hb,Obj.Hom.comp_apply,← Obj.Hom.mul_apply,l,Obj.Hom.zero_apply]

theorem obs_tests (s w) :
    Square.Observe.tests (t.obs B) ⊥ s w = t.tests B w s := by
  classical
  unfold tests
  induction s using Finset.induction_on with
  | empty => rw [Square.Observe.tests_empty, Finset.inf_empty]; rfl
  | insert _ _ _ ih =>
    rw [Square.Observe.tests_insert, Pi.inf_apply,ih,Finset.inf_insert]
    rfl

theorem image_probe (v L) {X} (hX : t.Small X) :
    (⨆ w, (t.probe v L w).map (t.sat X w)) = (t.red v X).cut (t.base v) L := by
  obtain ⟨d,hd,h⟩ := ((eventually_ge_atTop 0).and ((t.base v).ev_down_le L)).exists
  have k : (Lat.trim le_rfl h).map ((t.red v X).cut (t.base v) ((t.base v).down d)) =
      (t.red v X).cut (t.base v) L :=
    (t.red v X).rigid.cut_right _
  rw [← k,t.cut_red v hX.adm hd,t.read_sat _ _ hX,Low.digit,
    Obj.Hom.map_iSup, Obj.Hom.map_iSup]
  refine iSup_congr fun w => ?_
  rw [← t.trim_probe v h,probe_base,Obj.Hom.comp_map,Obj.Hom.comp_map]

theorem len_obs_image {X} (hX : t.Small X) (v) :
    len ((t.obs B v).image (t.sat X)) = v.2.weight * t.loss B v X := by
  change len (⨆ w, (t.probe v (t.lat B v) w).map (t.sat X w)) = _
  rw [t.image_probe v _ hX, loss, Sub.idx_of_le _ (t.lat_nonpos _ _)]
  exact (mul_div_cancel₀ _ v.2.weight_pos.ne').symm

theorem sec_growth' {X} (hX : t.Small X) :
    Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)) := by
  obtain ⟨s,hs⟩ := finite_support_of_eventually (t.lat_eventually B)
  have k := Square.Observe.tendsto_tests (t.obs B) (t.module_sat X) s
    (fun _ _ _ _ => t.obs_separates B) ⊥
  simp only [obs_tests, Pi.bot_apply, gap_eq,inf_bot_eq,Obj.Cut.len_bot,sub_zero, t.len_obs_image B hX] at k
  rw [deg,finsum_eq_sum_of_support_subset _ (s := s)]
  · refine ((t.tendsto_defect hX).neg.sub k).congr fun w => ?_
    rw [sec,t.sol_tests hs,inf_comm]
    unfold defect deficit
    ring
  · intro v hv
    by_contra h
    apply hv
    change v.2.weight * t.loss B v X = 0
    rw [loss,hs v h,Sub.idx_self,mul_zero]

end OAI.NumberTheory.ShaFiniteness.Tape
