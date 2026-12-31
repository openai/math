module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Funding
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Excess
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import OAI.NumberTheory.Langlands.Profile.Mass

/-! The slope criterion by the energy-decrease modulus. -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open Analysis.Langlands.Energy Tiles Angular Real _root_.MeasureTheory

private theorem log_budget {d M : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hM : 1 ≤ M) :
    (M - log d) * d ≤ 4 * M * d ^ (3/4 : ℝ) := by
  have h : M - log d ≤ 4 * M * exp (-log d / 4) := calc
    _ ≤ M * (1 + -log d) := by nlinarith only [hM, log_nonpos hd.le hd']
    _ ≤ M * (4 * exp (-log d / 4)) := by
      gcongr
      linarith only [add_one_le_exp (-log d / 4)]
    _ = _ := by ring
  refine (mul_le_mul_of_nonneg_right h hd.le).trans_eq ?_
  rw [mul_assoc, Real.rpow_def_of_pos hd]
  congr 1
  nth_rw 2 [← exp_log hd]
  rw [← exp_add]; congr 1; ring

variable {K : Sky}

private theorem edit {r : Ribbon K} {s : Side} {b : Band} (hb : b.Good)
    {g : Profile K.G} (h : g ≤ (r.slot s b).thick) :
    dist (r.slot s b).thick g ≤
      amp r s b * (b.w * (1 - s.mass g / b.m)) := by
  have hm : s.mass (r.slot s b).thick = b.m := r.slot_mass_eq hb s
  have hle : s.mass g ≤ b.m := (s.mass_mono (Filter.Eventually.of_forall h)).trans_eq hm
  rw [dist_comm, Profile.dist_of_le h]
  calc
    _ ≤ b.basis s * (s.mass (r.slot s b).thick - s.mass g) :=
      b.gap_low_le s (.of_forall h) ((r.inBand ..).mono fun _ hz e ↦ (hz e).1)
    _ ≤ b.basis s * (r.D.factor * (b.m - s.mass g)) := by
      rw [hm]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sub_nonneg.mpr hle) r.D.ge)
        (b.basis_pos _).le
    _ = _ := by
      have := hb.wp
      have := hb.mp
      rw [amp]
      field_simp

variable {α : Type*} {label : K.Z → α}
  (congr_E : ∀ {f g : Profile K.G}, f.toFun =ᵐ[K.κ] g.toFun → K.energy f = K.energy g)
  {r : Ribbon K} {L C : ℝ} {b : Band}

include congr_E

private theorem thick_loss (s : Side) (hb : b.Good) (hr : Reads label r)
    (h : MeshBudget K.energy label L C)
    {g : Profile K.G} (hle : g ≤ (r.slot s b).thick) (he : K.energy g ≠ ⊤) :
    (r.slot s b).energy ≤ (K.energy g).toReal +
      4 * tariff r s b L C * (1 - s.mass g / b.m) ^ (3/4 : ℝ) := by
  set d := 1 - s.mass g / b.m
  have hd : 0 ≤ d := sub_nonneg.mpr ((div_le_one hb.mp).mpr
    ((s.mass_mono (.of_forall hle)).trans_eq (r.slot_mass_eq hb s)))
  have hd' : d ≤ 1 := sub_le_self _ (div_nonneg (s.mass_nonneg _) hb.mp.le)
  have hedit : dist (r.slot s b).thick g ≤ amp r s b * (b.w * d) := edit hb hle
  rcases hd.eq_or_lt with hzero|hpos
  · have ha : dist (r.slot s b).thick g = 0 := by
      rw [← hzero, mul_zero, mul_zero] at hedit
      exact le_antisymm hedit dist_nonneg
    rw [Shape.energy, congr_E ((Profile.dist_eq_zero_iff ..).mp ha), ← hzero,
      Real.zero_rpow (by norm_num)]
    simp
  set n := -log b.w - log d
  have hn : 1 ≤ n := hb.log_bound.trans (by unfold n; linarith only [(log_nonpos hd hd')])
  have hv : exp (-n) = b.w * d := by
    rw [show -n = log b.w + log d by unfold n; ring, exp_add, exp_log hb.wp, exp_log hpos]
  have hp := slot_piece r s hb hr
  have hg : InBand b.t b.w (amp r s b) g :=
    ⟨fun z ↦ (hle z).trans (hp.band.1 z),
      fun z hz ↦ hp.band.2 z (((g.nonneg z).lt_of_ne hz.symm).trans_le (hle z)).ne'⟩
  refine (h.decrease (amp_pos r s hb).le hp hg he (hb.ws.trans (by norm_num))
    hn (by simp; positivity) hv.le hedit).trans ?_
  apply add_le_add le_rfl
  rw [tariff_eq _ _ hb]
  have hi := mul_le_mul_of_nonneg_left
    (log_budget hpos hd' (hb.log_bound.trans (le_add_of_nonneg_left h.L_nonneg)))
    (show 0 ≤ C * exp b.t * amp r s b ^ 2 * b.w from by
      have := h.C_nonneg; have := hb.wp; positivity)
  unfold n
  convert hi using 1 <;> ring

public theorem slope (s : Side) (hb : b.Good) (hr : Reads label r)
    (h : MeshBudget K.energy label L C)
    {u : ℝ} (hu : 4 * tariff r s b L C ≤ u) (hu₀ : 0 ≤ u)
    {S : Static} {F : Surface K S} (he : F.Excess)
    {A} (x : (F.slot (r.slot s b)).Cut A) :
    (↑((r.slot s b).energy - u * (1 - rk x) ^ (3/4 : ℝ)) : EReal) ≤ (F.fee _).bill x := by
  have hm := r.slot_mass_eq hb s
  refine he.slope (slot_pay r s hb hr h).1 (by rw [hm]; exact hb.mp) hu₀ ?_ x
  intro Z hZ hs
  rw [Shape.scalarBill, hm]
  refine le_trans ?_ (le_add_of_nonneg_right (EReal.coe_nonneg.mpr
    (mul_nonneg (sub_nonneg.mpr (hZ.otherMass hs)) Z.mass_nonneg)))
  by_cases hz : K.energy Z.thick = ⊤
  · rw [hz]; simp
  let g := Z.thick ⊓ (r.slot s b).thick
  have hae : g.toFun =ᵐ[K.κ] Z.thick.toFun :=
    hZ.mono fun _ h ↦ inf_eq_left.mpr h
  have eg := congr_E hae
  have hi := thick_loss congr_E s hb hr h (g := g) inf_le_right (eg.trans_ne hz)
  rw [eg, show s.mass g = Z.mass from by rw [Shape.mass, hs]; exact s.mass_congr hae] at hi
  have hp : 0 ≤ 1 - Z.mass / b.m :=
    sub_nonneg.mpr ((div_le_one hb.mp).mpr ((hZ.mass hs).trans_eq hm))
  rw [← EReal.coe_ennreal_toReal hz, EReal.coe_le_coe_iff, sub_le_iff_le_add]
  exact hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg hp _)))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
