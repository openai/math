module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Kit
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Bid

import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Defect
import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Budget

/-!
# Transfer of rebate to realification
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.HeckeWeil.AR Stage Tower WC
set_option synthInstance.maxSize 4096

variable {G : Scale}
  {κ : HX.Sig G} {C : HX G κ}
  {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {R : Curve C H t}
  {K : Type} [Field K] [NumberField K]
  {wt : FinPlace K → ℝ}

namespace RCPortal.Deck
variable [H.Rolls] {V : Venue K R}
  {D : Stage} {hotStage : FinPlace K → Stage}
  {M : ∀ v, (hotStage v).Motion}
  {d : Deck V D M}

variable {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj}
  {a : R.Bundle X X'} {b : R.Bundle Y Y'}


namespace Seed
variable {F J : Contour D M} (s : d.Seed a F) (z : d.Seed b J)

theorem sends (v : FinPlace K) (g) :
    ((s.hot v).map (z.hot v) g).Sends (F.base v) (J.base v) := by
  rw [← s.base, ← z.base]
  exact Heat.Link.sends ..

variable {f : X ⟶ₕ Y}

theorem carries [R.Sound] (v : FinPlace K) {g} (h : a.Spec b (std v.1) f g)
    {u y} (le : (s.cold.map z.cold f).map u ≤ y) :
    ((s.hot v).map (z.hot v) g).Carries (F.red v u) (J.red v y) := by
  obtain ⟨U,rfl⟩ := s.cold.cut_surj u
  obtain ⟨T,rfl⟩ := z.cold.cut_surj y
  have e : z.cold.cut (f.image U ⊔ T) = z.cold.cut T := by
    rw [z.cold.cut_sup,s.cold.cut_image z.cold,sup_eq_right.mpr le]
  rw [← e]
  exact Heat.Link.Models.carries (s.red v _) (z.red v _) (h.red_maps le_sup_left)

variable [R.Graded]
    (unit : ∀ v, (M v).unit = 1)
    (weight : ∀ v, wt v = (Module.finrank ℚ K : ℝ)⁻¹)
include unit weight


private theorem defect (v : FinPlace K) {g} (h : a.Spec b (std v.1) f g)
    (U T) (r : ℝ) :
    ∃ x ≤ V.share v (b.red (std v.1) (f.pass U T))
        (g.pass (a.red (std v.1) U) (b.red (std v.1) T)),
      HasSt x (wt v * F.defect J (s.cold.map z.cold f) (s.sends z v g)
        (s.cold.cut U) (z.cold.cut T) r) := by
  unfold Contour.defect
  rcases le_total r 0 with hr|hr
  · have k (w : (J.bar v r).Cut) : len w = 0 := by
      apply le_antisymm _ w.len_nonneg
      refine w.len_le_vol.trans ?_
      have e := (J.base v).down_anti hr
      rw [Lat.down_zero] at e
      rw [Contour.bar, Lat.vol_window,gap,inf_eq_left.mpr e,sub_self,mul_zero]
    rw [k,k,sub_self,mul_zero]
    exact ⟨0,HX.Obj.Sub.leak_nonneg ..,HasSt.zero⟩

  have j := Heat.Link.Models.defect (unit v) (s.base v) (z.base v)
    (((s.hot v).base_down hr).trans (congrArg (fun L => L.down r) (s.base v)))
    (((z.hot v).base_down hr).trans (congrArg (fun L => L.down r) (z.base v)))
    (brief_rollIm _ (HasSt.ofReal G r).bdd)
    (brief_rollIm _ (HasSt.ofReal G r).bdd)
    (s.red v U) (z.red v T) (z.red v (f.pass U T))
    (HX.Hom.image_le.mpr (fun _ _ hx =>
      HX.Hom.mem_preimage.mpr (g.apply_mem_rollIm hx)))
    (h.pass_le U T)
    (s.sends z v g) ((s.sends z v g).down r)
  rw [← s.cold.cut_image z.cold, ← z.cold.cut_sup]
  refine ⟨_, ?_, V.st_share weight v j⟩
  rw [Venue.share, HX.Hom.image_sup]
  -- expand only the outer join
  rw [HX.Hom.image_sup _ ((g.image _) ⊔ _) _]
  refine (HX.Obj.Sub.leak_sup_le ..).trans ?_
  rw [HX.Obj.Sub.leak_self,add_zero]
  exact le_rfl


variable {g : ∀ p, X' p ⟶ₕ Y' p}

theorem sum_defect (h : a.Arrow b f g) (U T) (S : Finset (FinPlace K)) (r : FinPlace K → ℝ) :
    G.ofReal (∑ v ∈ S, wt v * F.defect J (s.cold.map z.cold f) (s.sends z v (g (std v.1)))
      (s.cold.cut U) (z.cold.cut T) (r v)) ≤ₐ[2] a.rebate b f U T := by
  obtain ⟨N,k⟩ := V.le_sum_leak S
    (fun p => b.red (std p) (f.pass U T))
    (fun p => (g (std p)).pass (a.red (std p) U) (b.red (std p) T))
    (fun v _ => s.defect z unit weight v (h.spec (V.has v.1)) U T (r v))
  apply k.trans
  simp_rw [← (h.spec (V.has _)).refund_eq U T]
  exact AlmostLE.of_le <| sum_le_sumOn (a.legal_refund_p b f U T) std_injective N
    (fun p _ => d.pays p) (fun _ _ => a.refund_nonneg ..)


theorem rebate [C.Compact] [D.Strict] (h : a.Arrow b f g)
    (u y) (S : Finset (FinPlace K)) (r : FinPlace K → ℝ) :
    s.deg u + z.deg y +
      ↑(∑ v ∈ S, wt v * F.defect J (s.cold.map z.cold f) (s.sends z v (g (std v.1))) u y (r v)) ≤
      s.deg (u ⊓ (s.cold.map z.cold f).comap y) +
        z.deg ((s.cold.map z.cold f).map u ⊔ y) := by
  apply le_trans (s.two z f u y _ 0 ?_)
  · rw [WithBot.coe_zero,add_zero]
  · rintro U T rfl rfl bu bt
    rw [St.cast_zero, add_zero]
    rtrop only [s.sum_defect z unit weight h U T S r,
      h.grade_rebate U T (by rtrop) (by rtrop)]

end OAI.NumberTheory.ShaFiniteness.RCPortal.Deck.Seed
