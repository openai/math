module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Tent
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.ProfileDense

/-!
# Density

Approximation by tents, respecting a fixed top, radial band and
energy. The graph lattice density principle reduces this to
interpolation at pairs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Analysis.Langlands.Square Filter MeasureTheory Set Topology

private lemma budget {a b : ℝ} (h : a ≠ b) (t u : ℝ) :
    ∃ k c : ℝ, k*a+c = t ∧ k*b+c = u := by
  let k := (t-u)/(a-b)
  have : k*(a-b) = t-u := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  exact ⟨k,t-k*a, by ring, by linarith⟩

lemma pilot_pair {x y : Angle} (hx : x ∈ arcOpen) (hy : y ∈ arcOpen) (ne : x ≠ y)
    (t u : ℝ) : ∃ f, Pilot f ∧ f x = t ∧ f y = u := by
  obtain ⟨L,hL⟩ : ∃ L : ℂ →L[ℝ] ℝ, L (dir x) ≠ L (dir y) := by
    by_contra! h
    have e : dir x = dir y := Complex.ext (h Complex.reCLM) (h Complex.imCLM)
    have k : (x,(1:ℝ)) = (y,1) :=
      by apply injOn_ray; exact ⟨hx,by simp⟩; exact ⟨hy,by simp⟩; simp [ray,e]
    exact ne (congrArg Prod.fst k)
  obtain ⟨k,c,a,b⟩ := budget hL t u
  exact ⟨fun x => k * L (dir x)+c, ⟨c,k • L,fun x => add_comm ..⟩,a,b⟩

lemma mirror (k c) : Sails (fun x => k * Real.exp x.2 + c) := by
  convert (Sails.rate k).add (.flat c) using 1
  ext; simp [rate,radius,flat,Real.exp_neg]

lemma sails_pair {x y : Xi} (hx : x.1 ∈ arcOpen) (hy : y.1 ∈ arcOpen) (f : Image) :
    ∃ g, Sails g ∧ g x = f x ∧ g y = f y := by
  by_cases a : x.1 = y.1
  · by_cases b : x.2 = y.2
    · rw [Prod.ext a b]
      exact ⟨_,.flat (f y),rfl,rfl⟩
    obtain ⟨k,c,i,j⟩ := budget (Real.exp_injective.ne b) (f x) (f y)
    exact ⟨_,mirror k c,i,j⟩
  obtain ⟨_,p,i,j⟩ := pilot_pair hx hy a (f x) (f y)
  exact ⟨_,.sharp 0 p,by simp [sharp,rate_zero,i], by simp [sharp,rate_zero,j]⟩

variable {a b : ℝ} {x : Xi}

lemma spot (hx : x.2 ∈ Ioo a b) (t) :
    ∃ g, Tent g ∧ t ≤ g x ∧ ∀ z, z.2 ∉ Ioo a b → g z = 0 := by
  obtain ⟨k,hk,h⟩ : ∃ k : ℝ, 0 < k ∧ t ≤ k * (Real.exp b - Real.exp x.2) :=
    let ⟨_,w,h⟩ := exists_gt (max 0 (t / (Real.exp b - Real.exp x.2))) |>.imp fun _ => max_lt_iff.mp
    ⟨_,w,(div_le_iff₀ (sub_pos.mpr (Real.exp_lt_exp.mpr hx.2))).mp h.le⟩
  obtain ⟨j,hj,h'⟩ : ∃ j : ℝ, 0 < j ∧ t ≤ j * (Real.exp x.2 - Real.exp a) :=
    let ⟨_,w,v⟩ := exists_gt (max 0 (t / (Real.exp x.2 - Real.exp a))) |>.imp fun _ => max_lt_iff.mp
    ⟨_,w,(div_le_iff₀ (sub_pos.mpr (Real.exp_lt_exp.mpr hx.1))).mp v.le⟩
  have B : Beam (fun z => k * (Real.exp b - Real.exp z.2)) := by
    convert Beam.sharp (.const (k * Real.exp b)) hk using 1
    ext
    simp [sharp,rate,radius,Real.exp_neg,mul_sub]
  have S : Sails (fun z => j * (Real.exp z.2 - Real.exp a)) := by
    simpa [mul_add,sub_eq_add_neg,mul_neg] using mirror j (-(j * Real.exp a))
  refine ⟨_,B.tent.cut (S.sup .zero) le_sup_right, le_min (le_max_of_le_left h)
    (le_max_of_le_left h'),fun z hz => ?_⟩
  simp only [Pi.inf_apply,Pi.sup_apply,Pi.zero_apply]
  refine le_antisymm ?_ (le_min (le_max_right ..) (le_max_right ..))
  by_cases u : a < z.2
  · exact min_le_of_left_le (max_le (mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr
      (Real.exp_le_exp.mpr (not_lt.mp fun v => hz ⟨u,v⟩)))) le_rfl)
  · exact min_le_of_right_le (max_le (mul_nonpos_of_nonneg_of_nonpos hj.le (sub_nonpos.mpr
      (Real.exp_le_exp.mpr (not_lt.mp u)))) le_rfl)

private lemma density₀ {f} (hf : Frame f) (hi : InBand f (Ioo a b)) :
    ∃ g : ℕ → Image, (∀ n, Tent (g n) ∧ InBand (g n) (Ioo a b)) ∧
      ∀ᵐ x ∂rays, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  let i := (univ : Set Angle) ×ˢ Ioo a b
  have mi : MeasurableSet i := MeasurableSet.univ.prod measurableSet_Ioo
  have : IsFiniteMeasure (rays.restrict i) := ⟨by simp [i,rays_band]⟩
  obtain ⟨g,h,k⟩ := lattice_dense (fun f => Tent f ∧ InBand f (Ioo a b))
    ⟨_,Tent.zero,inBand_zero _⟩
    (fun _ _ h k => ⟨h.1.sup k.1,h.2.sup k.2⟩)
    (fun _ _ h k => ⟨h.1.inf k.1,h.2.weaken (.of_forall (h.1.inf k.1).nn)
      (.of_forall fun _ => min_le_left ..)⟩)
    hf.meas.restrict ((ae_restrict_mem mi).and
      (ae_restrict_of_ae (ae_rays.and hf.nonneg))) (by
        rintro x ⟨⟨_,hx⟩,ax,_⟩ y ⟨_,ay,ny⟩ _ he
        obtain ⟨g,s,e,d⟩ := sails_pair ax ay f
        obtain ⟨u,t,r,v⟩ := spot hx (f x)
        have w := t.cut (s.sup .zero) le_sup_right
        have b : InBand u (Ioo a b) := .of_forall fun z n => by_contra fun k => n (v z k)
        exact ⟨_,⟨w,b.weaken (.of_forall w.nn) (.of_forall fun _ => min_le_left ..)⟩,
          w.sails.continuous.continuousAt,w.sails.continuous.continuousAt,
          (sub_lt_self _ he).trans_le (le_min r (le_max_of_le_left e.ge)),
          lt_of_le_of_lt (min_le_of_right_le (max_le d.le ny)) (lt_add_of_pos_right _ he)⟩)
  refine ⟨g,h,?_⟩
  filter_upwards [hi,ae_all_iff.mpr (fun n => (h n).2),(ae_restrict_iff' mi).mp k] with x a r t
  by_cases e : x ∈ i
  · exact t e
  rw [not_ne_iff.mp fun j => e ⟨trivial,a j⟩]
  simp_rw [show ∀ n, g n x = 0 from fun n => not_ne_iff.mp fun j => e ⟨trivial,r n j⟩]
  exact tendsto_const_nhds

structure Approaches (f : Image) (g : ℕ → Image) : Prop where
  ae : ∀ᵐ x ∂rays, Tendsto (fun n => g n x) atTop (𝓝 (f x))
  major : ∃ b, Frame b ∧ ∀ n, g n ≤ᵐ[rays] b

lemma density {f t d} (hf : Frame f) (ht : 0 ≤ t) (hd : 0 ≤ d) (top : TopLE f t)
    (he : EnergyLE f d) (hi : InBand f (Icc a b)) :
    ∃ g, (∀ n, Tent (g n) ∧ Mask (g n) (Icc a b) ∧ TopLE (g n) t ∧ EnergyLE (g n) d) ∧
      Approaches f g := by
  obtain ⟨u,h,k⟩ := density₀ hf (hi.of_ae Ioo_ae_eq_Icc.symm.le)
  let m := flat t ⊓ rate d
  let g n := u n ⊓ m
  have T n : Tent (g n) := (h n).1.cut (.inf (.flat t) (.rate d))
    (fun x => le_min ht (rate_nonneg hd x))
  have B n := ((h n).2.widen Ioo_subset_Icc_self).weaken
    (.of_forall (T n).nn) (.of_forall fun _ => min_le_left ..)
  have Z n : TopLE (g n) t := .of_forall fun _ =>
    min_le_of_right_le (min_le_left ..)
  have N := narrow_Icc (le_refl (b-a))
  refine ⟨g,fun n => ⟨T n,mask_of_topLE N (T n).sails.continuous.aemeasurable
    (.of_forall (T n).nn) (Z n) (B n),Z n,
    .of_forall fun x => (le_div_iff₀' (radius_pos x)).mp
      (min_le_of_right_le (min_le_right ..))⟩,?_,?_⟩
  · filter_upwards [k,top,he] with x r t e
    rw [← show min (f x) (m x) = f x from min_eq_left
      (le_min t ((le_div_iff₀' (radius_pos x)).mpr e))]
    exact r.min tendsto_const_nhds
  · refine ⟨_,(mask_slab N measurableSet_Icc (reg_const t) (.of_forall fun _ => ht)).toFrame,
      fun n => ?_⟩
    filter_upwards [B n,Z n] with x k z
    by_cases h : x.2 ∈ Icc a b
    · rwa [slab_of_mem _ h]
    · rw [slab_of_notMem _ h]
      exact (not_ne_iff.mp (mt k h)).le

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
