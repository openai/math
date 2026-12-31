module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.BandLaw
import OAI.NumberTheory.Langlands.GaloisReciprocity.RibbonProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.RibbonEst.RibbonMarginal
import OAI.NumberTheory.Langlands.RectangularProfile

/-!
# The uniform band law

Pool by Ribbon. For a single prime power use marginal estimates for upper
bounds and the measure of overlap for the total when matched.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.RibbonEst

open Tiles Angular LeftMarginal _root_.MeasureTheory Real TimeGroup Set
open scoped Classical
variable {K : Sky} {S : Static} {F : Surface K S}

private theorem joins (d : Shot) (X Y : Shape K) (h : 0 < d.area X Y) :
    ∃ x y, X.thick x ≠ 0 ∧ Y.thick y ≠ 0 ∧ Joins K d x y := by
  obtain ⟨x,k,hx,hy⟩ := witness d X.thick Y.thick h.ne'
  refine ⟨_,_,hx,hy,?_⟩
  rw [Joins, Shot.jump]
  cases d.start
  · exact ⟨k,rfl⟩
  · exact ⟨k,inv_mul_cancel_right ..⟩

variable {s : Side} {b c : Band} (r : Ribbon K)
    (hb : b.Good) (hc : c.Good)
    {d : Shot} (hs : d.start = s)

private theorem den :
    Band.singleDen r.D d b c = b.m * (omega d * level r c) := by
  unfold Band.singleDen level; ring

include hc hs in
private theorem ratio_bound (z : K.Z) (hz : (r.slot s b).thick z ≠ 0) :
    ratio d (r.slot s.flip c).thick z ≤ omega d * level r c := by
  rw [ratio_eq r hc hs (r.mem_support hz).2]
  exact mul_le_mul_of_nonneg_left (by split; exact le_rfl; exact (pos r hc).le) (omega_pos d).le

include hb hc hs in
private theorem one_area :
    d.area (r.slot s b) (r.slot s.flip c) ≤ Band.singleDen r.D d b c := by
  rw [den r, ← slot_mass r hb s]
  subst s
  exact bound_one d (.of_forall (ratio_bound r hc rfl))

include hb hc hs in
private theorem one_bound (hd : d.Valid K) :
    Bound (fun _ : Unit => d) (r.slot s b) (r.slot s.flip c) (Band.singleDen r.D d b c) 1 where
  pos := by rw [den r]; exact mul_pos hb.mp (mul_pos (omega_pos d) (pos r hc))
  side := fun _ => hs
  on _ := ⟨hd,r.short hb _,r.short hc _⟩
  bound := ⟨omega d * level r c, by rw [den r, slot_mass r hb, mul_one], fun z hz =>
    by simpa using ratio_bound r hc hs z hz⟩

private theorem length (a b w : ℝ) :
    min (a+w) (b+w) - max a b = w - |a-b| := by
  rcases le_total a b with h|h
  · rw [min_eq_left (by linarith), max_eq_right h, abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right (by linarith), max_eq_left h, abs_of_nonneg (by linarith)]
    ring

private def overlap (a u t w : ℝ) : Set K.Z :=
  rect (max a (u-t)) (min (a+w) ((u-t)+w)) r.carrier

private theorem overlap_mem (a u t w : ℝ) (z : K.Z) :
    z ∈ overlap r a u t w ↔ (z.1.toAdd ∈ Ioc a (a+w) ∧ z.2 ∈ r.carrier) ∧
      z.1.toAdd + t ∈ Ioc u (u+w) := by
  simp [overlap]; grind

include hb hc hs in
private theorem total (hplus : K.frob d.p ^ d.j ∈ r.D.H) (hw : b.w = c.w) :
    (1 - |Band.gap s b c - delay d| / b.w) * Band.singleDen r.D d b c ≤
      d.area (r.slot s b) (r.slot s.flip c) := by
  let t := step s (delay d)
  let A := overlap r b.t c.t t b.w
  let val := level r b * (omega d * level r c)
  have eq (z : K.Z) :
      dens d.start (r.slot s b).thick z * ratio d (r.slot s.flip c).thick z =
        A.indicator (fun _ => val) z := by
    have iff : z ∈ A ↔ z ∈ r.support b ∧ z.1.toAdd + step s (delay d) ∈ c.times := by
      unfold A
      rw [overlap_mem]
      refine and_congr Iff.rfl ?_
      rw [hw]; rfl
    rw [hs,density r hb]
    by_cases h : z ∈ r.support b
    · rw [ite_eq_left h, ratio_eq r hc hs h.2]
      simp [indicator,iff,h,hplus,val]
    · simp [indicator,iff,h]
  have m : MeasurableSet A := measurableSet_rect r.clopen.isOpen.measurableSet
  have dist : |b.t - (c.t-t)| = |Band.gap s b c - delay d| := by
    unfold t
    cases s
    · rw [abs_sub_comm]; simp [Band.gap,step]; ring_nf
    · simp [Band.gap,step]; ring_nf
  rw [den r, Shot.area, contact, funext eq, integral_indicator m, setIntegral_const, smul_eq_mul]
  unfold A overlap
  rw [kappa_real_rect, r.prob, length, dist]
  have vp : 0 < val := mul_pos (pos r hb) (mul_pos (omega_pos d) (pos r hc))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left ..) (inv_nonneg.mpr r.D.pos.le)) vp.le)
  apply le_of_eq
  unfold val
  rw [show level r b = r.D.factor * b.m / b.w from rfl]
  field_simp [hb.wp.ne', r.D.pos.ne']

include hb hc hs in
private theorem match_one (hf : F.Sound) (hd : d.Valid K)
    (hplus : K.frob d.p ^ d.j ∈ r.D.H) (hw : b.w = c.w) :
    Balanced F (fun _ : Unit => d) (r.slot s b) (r.slot s.flip c)
      (Band.singleDen r.D d b c) (|Band.gap s b c - delay d| / b.w) := by
  have h₂ := one_bound r hc hb (d := d.flip) (s := s.flip) (by simp [hs]) hd
  have e : Band.singleDen r.D d.flip c b = Band.singleDen r.D d b c := by
    rw [Band.singleDen,Band.singleDen,omega_flip,hw]; ring
  rw [Side.flip_flip,e] at h₂
  have he := le_add_of_nonneg_right (a := (1 : ℝ))
    (div_nonneg (abs_nonneg (Band.gap s b c - delay d)) hb.wp.le)
  exact balanced hf ((one_bound r hb hc hs hd).mono he) (h₂.mono he)
    (by simpa using total r hb hc hs hplus hw)

include hb in
private theorem home_couple (s : Side) (D : District K) :
    Band.Couples D ((Ribbon.home D).slot s b) := by
  let r := Ribbon.home D
  intro ι _ Y hy σ _ g score hg
  have ha (j) (z : K.Z) :
      dens s (r.slot s b).thick (z * (1,g j)) = dens s (r.slot s b).thick z := by
    rw [density r hb,density r hb]
    refine if_congr ?_ rfl rfl
    rw [r.mem_support_iff, r.mem_support_iff,Prod.fst_mul,Prod.snd_mul]
    change (_ ∧ z.2 * g j ∈ D.H) ↔ _
    simp [D.H.mul_mem_cancel_right (hg j)]
    exact fun _ => Iff.rfl
  have hm : 0 < (r.slot s b).mass := by rw [slot_mass r hb]; exact hb.mp
  obtain ⟨z,i,hz,h⟩ := couple hm hy (fun j => (1,g j)) score ha
  exact ⟨z,i,(r.mem_support hz).2,h⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.RibbonEst

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Band

open Angular RibbonEst

public theorem theorem_proved : Theorem := by
  intro B
  obtain ⟨C,h⟩ := Ribbon.theorem_proved B
  refine ⟨C,fun D F law hf => ?_⟩
  let r := Ribbon.home D
  have t := h F r law hf
  exact {
    mass := t.mass
    other := t.other
    coupled hb s := home_couple hb s D
    witness := joins
    area_le _ _ _ hb hc _ hs := one_area r hb hc hs
    rate s b c hb hc d hd hs := by
      intro X Y A x y hxy
      have h := (one_bound r hb hc hs hd).rate hf hxy
      rw [one_mul, Fintype.sum_unique] at h
      exact h
    matched _ _ _ hb hc _ hd hs := match_one r hb hc hs hf hd
    pooled := t.pooled
  }

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Band
