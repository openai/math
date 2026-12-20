module

public import OAI.NumberTheory.ShaFiniteness.FS.Send
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Neutral

/-!
# Prefix projection for a radix

For a prime `q` and `0 ≤ d`, we project the square to its first `d` units of width, along
the shift by the `d`-power of `q`. This "low" projection is horizontally integral.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Square
open Stage.Obj OAI.NumberTheory.HeckeWeil.AR Function WC.Bundle
variable {D : Script} (S : Square D) (q : Nat.Primes) {d v w : ℝ}

private theorem split_two (hd : 0 ≤ d) (hw : d ≤ w) (x : (S.V w).obj) :
    ∃ a b, S.send 1 d w a + S.send (D.pow q d) (w-d) w b = x := by
  have e := S.radix_sup q hd (sub_nonneg.mpr hw) (add_sub_cancel d w).symm
  have hx : x ∈ (⊤ : (S.V w).obj.Cut) := Cut.mem_top
  rw [← e] at hx
  obtain ⟨_,ha,_,hb,h⟩ := Cut.mem_sup.mp hx
  obtain ⟨a,rfl⟩ := Hom.mem_range.mp ha
  obtain ⟨b,rfl⟩ := Hom.mem_range.mp hb
  exact ⟨a,b,h⟩

theorem split_radix (hd : 0 ≤ d) (x : (S.V w).obj) :
    ∃ v ≤ d, v ≤ w ∧ ∃ a b, S.send 1 v w a + S.send (D.pow q d) (w-d) w b = x := by
  rcases le_total d w with h|h
  · exact ⟨_,le_rfl,h,S.split_two q hd h x⟩
  · exact ⟨w,h,le_rfl,x,0,by simp⟩

theorem eq_radix (hd : 0 ≤ d) {Z : S.W.C.Obj} {f g : (S.V w).obj ⟶ₒ Z}
    (l : ∀ v, v ≤ d → v ≤ w → f.comp (S.send 1 v w) = g.comp (S.send 1 v w))
    (r : ∀ v, v + d ≤ w →
      f.comp (S.send (D.pow q d) v w) = g.comp (S.send (D.pow q d) v w)) :
    f = g := by
  apply Hom.ext
  intro x
  obtain ⟨v,hv,hw,a,b,rfl⟩ := S.split_radix q hd x
  rw [map_add,map_add,← Hom.comp_apply,l v hv hw, ← Hom.comp_apply f,
    r _ (sub_add_cancel _ _).le]
  rfl

/-- Construction for long widths: invert an integral isomorphism of semistable bundles. -/
private theorem low_long (hd : 0 ≤ d) (hw : d ≤ w) :
    ∃ p, (S.V w).Integral (S.V d) p ∧
      p.comp (S.send 1 d w) = 1 ∧ p.comp (S.send (D.pow q d) (w-d) w) = 0 := by
  let F := (S.send 1 d w).comp (fst _ (S.V (w-d)).obj) +
    (S.send (D.pow q d) (w-d) w).comp (snd ..)
  have hi : ((S.V d).prod (S.V (w-d))).Integral (S.V w) F :=
    (Integral.comp (S.send_integral Op.good_one (D.wc_one hw)) (integral_fst ..)).add
      (Integral.comp (S.send_integral (D.good_pow _ hd)
        (D.wc_pow _ hd (sub_add_cancel _ _).le)) (integral_snd ..))
  have hs : Surjective F := by
    intro x
    obtain ⟨a,b,h⟩ := S.split_two q hd hw x
    exact ⟨(a,b),h⟩
  have hj : Injective F := by
    have h := F.rank ⊤
    rw [Hom.map_top, Hom.range_eq_top.mpr hs, top_inf_eq, len_top, len_top, vol_prod,
      S.V_vol_eq hd, S.V_vol_eq (sub_nonneg.mpr hw), S.V_vol_eq (hd.trans hw)] at h
    exact Hom.ker_eq_bot.mp (len_eq_zero.mp (by linarith))
  let e : (S.V d).obj ×ₒ (S.V (w-d)).obj ≅ₒ (S.V w).obj := ⟨F,hj,hs⟩
  refine ⟨(fst ..).comp e.symm.hom, (integral_fst ..).comp (hi.inverse e.symm_apply_apply
    e.apply_symm_apply ?_), ?_, ?_⟩
  · rw [((S.neutral d).prod (S.neutral (w-d))).mass,(S.neutral w).mass]
  · exact Hom.ext fun a => by
      have h : e (a,0) = S.send 1 d w a := by
        change F _ = _
        simp [F]
      rw [Hom.comp_apply,← h]
      exact congrArg Prod.fst (e.symm_apply_apply _)
  · exact Hom.ext fun b => by
      have h : e (0,b) = S.send (D.pow q d) (w-d) w b := by
        change F _ = _
        simp [F]
      rw [Hom.comp_apply,← h]
      exact congrArg Prod.fst (e.symm_apply_apply _)

theorem exists_low (d w : ℝ) : ∃ p, (S.V w).Integral (S.V d) p ∧
    (∀ v, v ≤ d → v ≤ w → p.comp (S.send 1 v w) = S.send 1 v d) ∧
    (∀ v, v + d ≤ w → p.comp (S.send (D.pow q d) v w) = 0) := by
  rcases le_total d 0 with h | hd
  · have := S.subsingleton_V h
    exact ⟨0,integral_zero .., fun _ _ _ => Hom.ext fun _ => Subsingleton.elim ..,
      fun _ _ => Hom.ext fun _ => Subsingleton.elim ..⟩
  rcases le_total w d with h|h
  · refine ⟨_,S.send_integral Op.good_one (D.wc_one h),
      fun _ _ hv => S.send_one_trans hv h,fun v hv => Hom.ext fun x => ?_⟩
    rw [(S.subsingleton_V (show v ≤ 0 by linarith)).elim x 0,map_zero,map_zero]
  obtain ⟨p,hp,l,r⟩ := S.low_long q hd h
  refine ⟨p,hp,fun v hv _ => ?_,fun v hv => ?_⟩
  · rw [← S.send_one_trans hv h, ← Hom.assoc,l]
    rfl
  · rw [← S.send_comp_one (D.good_pow q hd) (D.wc_pow _ hd (sub_add_cancel w d).le)
      (show v ≤ w-d by linarith),← Hom.assoc,r,Hom.zero_comp]

/-- Prefix projection. -/
def low (d w) := (S.exists_low q d w).choose

theorem low_integral (d w) : (S.V w).Integral (S.V d) (S.low q d w) :=
  (S.exists_low q d w).choose_spec.1

theorem low_left (hv : v ≤ d) (hw : v ≤ w) :
    (S.low q d w).comp (S.send 1 v w) = S.send 1 v d :=
  (S.exists_low q d w).choose_spec.2.1 _ hv hw

theorem low_right (hw : v + d ≤ w) :
    (S.low q d w).comp (S.send (D.pow q d) v w) = 0 :=
  (S.exists_low q d w).choose_spec.2.2 _ hw

theorem low_short (hw : w ≤ d) : S.low q d w = S.send 1 w d := by
  rw [← S.low_left q hw le_rfl, S.send_one_self]
  rfl

@[simp] theorem low_self (d) : S.low q d d = 1 := by
  rw [S.low_short q le_rfl, S.send_one_self]

theorem low_surjective (hw : d ≤ w) : Surjective (S.low q d w) := by
  have h := S.low_left q le_rfl hw
  rw [S.send_one_self] at h
  exact fun x => ⟨_,DFunLike.congr_fun h x⟩

theorem low_prefix (d) (hw : v ≤ w) :
    (S.low q d w).comp (S.send 1 v w) = S.low q d v := by
  rcases le_total d 0 with h|hd
  · exact Hom.ext fun _ => (S.subsingleton_V h).elim ..
  refine S.eq_radix q hd (fun u hu hv => ?_) (fun u hu => ?_)
  · rw [Hom.assoc,S.send_one_trans hv hw,S.low_left q hu (hv.trans hw),S.low_left q hu hv]
  · rw [Hom.assoc,S.one_comp_send (D.good_pow q hd) hw (D.wc_pow _ hd hu),
      S.low_right q (hu.trans hw),S.low_right q hu]

theorem low_ker (hd : 0 ≤ d) (w) :
    (S.low q d w).ker = (S.send (D.pow q d) (w-d) w).range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨v,hv,hw,a,b,rfl⟩ := S.split_radix q hd x
    rw [Hom.mem_ker,map_add, ← Hom.comp_apply, S.low_left q hv hw,
      ← Hom.comp_apply (S.low q d w), S.low_right q (sub_add_cancel _ _).le,
      Hom.zero_apply,add_zero] at hx
    have : a = 0 := S.send_one_inj hv (hx.trans (map_zero _).symm)
    rw [this,map_zero,zero_add]
    exact Hom.mem_range.mpr ⟨_,rfl⟩
  · intro x hx
    obtain ⟨b,rfl⟩ := Hom.mem_range.mp hx
    exact Hom.mem_ker.mpr (DFunLike.congr_fun (S.low_right q (sub_add_cancel _ _).le) b)

end OAI.NumberTheory.ShaFiniteness.Square
