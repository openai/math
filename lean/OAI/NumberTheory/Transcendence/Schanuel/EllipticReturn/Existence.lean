module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Disk
public import OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.Basic
import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Lifting
import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Selection

/-! Existence of elliptic return disks. -/

noncomputable section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Travel

open UpperHalfPlane MatrixGroups Set Filter Metric Real Return MeasureTheory
open scoped Topology
local notation "SL" => SL(2, ℤ)

/-- Correction set with additive toll. -/
structure Stops where
  S : Set SL
  finite : S.Finite
  one : 1 ∈ S
  adjust (g : SL) : ∃ d ∈ S, g*d ∈ Deck
  toll : ℝ
  nonneg : 0 ≤ toll
  bound (d : SL) : d ∈ S → log 2 + log (size d) ≤ toll

lemma stops : Nonempty Stops := by
  obtain ⟨s, fs, fix⟩ := cosets Deck
  obtain ⟨c, hc⟩ := ((fs.insert 1).image (fun d => log 2 + log (size d))).bddAbove
  refine ⟨⟨insert 1 s, fs.insert _, mem_insert _ _, ?_,
    max c 0, le_max_right _ _,
    fun d hd => le_max_of_le_left (hc (mem_image_of_mem _ hd))⟩⟩
  intro g
  obtain ⟨d,hd,m⟩ := fix g
  exact ⟨d, mem_insert_of_mem _ hd, m⟩

variable {l : ℍ → ℂ} {H r Y ε : ℝ} {a : CompactRegion} {v : ℍ}

lemma Stops.pay (s : Stops) (hY : r + s.toll ≤ Y) {τ : ℍ} (ha : Affordable r τ)
    (γ : Deck) (h : ∃ d ∈ s.S, d • γ⁻¹ • τ ∈ inner) :
    TileSize Y γ ∧ ∃ d ∈ s.S, InTile Y (d • γ⁻¹ • τ) := by
  obtain ⟨d,hd,hw⟩ := h
  let g := γ.val * d⁻¹
  let w := d • γ⁻¹ • τ
  have e : τ = g • w := by
    unfold g w
    rw [mul_smul,inv_smul_smul]
    exact (smul_inv_smul γ τ).symm
  have cost := ha g w hw e
  have iw : w.im ≤ Y := by
    linarith only [cost,log_nonneg (one_le_size g),hY,s.nonneg]
  refine ⟨?_,d,hd,hw.2.le,iw,hw.1.le⟩
  have b := log_le_log (size_pos _) (size_mul g d)
  rw [log_mul (by norm_num) (mul_pos (size_pos _) (size_pos _)).ne',
      log_mul (size_pos _).ne' (size_pos _).ne',
      show g*d = γ.val from inv_mul_cancel_right _ _] at b
  intro i j
  rw [← Int.norm_eq_abs]
  refine (entry_le _ _ _).trans ((log_le_iff_le_exp (size_pos _)).mp ?_)
  linarith only [b,cost,hY,w.im_pos,s.bound d hd]

def gap (a : CompactRegion) (τ : ℍ) : ℝ := ‖(τ : ℂ) - (a.val : ℂ)‖

def fits (s : Stops) (u : Disk l H r ε a v) (z : Circle) (γ : Deck) : Prop :=
  (∃ d ∈ s.S, d • γ⁻¹ • u.τ z ∈ inner) ∧
  (gap a (γ⁻¹ • u.τ z) < exp (-H) ∨ 1/2 < u.q z)

lemma fits_exists (s : Stops) (h : Lambda l) (lift : CanLift l H) (hH : 0 ≤ H)
    (u : Disk l H r ε a v) (z : Circle) :
    ∃ γ, fits s u z γ := by
  by_cases good : u.q z < 1
  · have near := (u.hit z good).trans
      (exp_le_exp.mpr (show -4*H ≤ -2*H by linarith only [hH]))
    obtain ⟨w,hw,e,b⟩ := lift a _ near
    obtain ⟨γ,hγ⟩ := (h.fiber _ _).mp e
    refine ⟨γ,⟨1,s.one,?_⟩,Or.inl ?_⟩
    · rw [one_smul,←hγ,inv_smul_smul]; exact hw.1
    · rw [←hγ,inv_smul_smul]; exact b
  · obtain ⟨g,w,iw,e⟩ := reduce (u.τ z)
    obtain ⟨d,hd,m⟩ := s.adjust g
    refine ⟨⟨_,m⟩,⟨d,hd,?_⟩,Or.inr (by linarith only [good])⟩
    change d • (g*d)⁻¹ • u.τ z ∈ inner
    rwa [mul_inv_rev,mul_smul,smul_inv_smul,e,inv_smul_smul]

lemma fits_open (s : Stops) (u : Disk l H r ε a v) (γ : Deck) :
    IsOpen {z | fits s u z γ} := by
  have cu : Continuous fun z : Circle => u.τ z :=
    isEmbedding_coe.continuous_iff.mpr
      (u.hol.continuousOn.comp_continuous continuous_subtype_val circle_mem)
  have cg : Continuous fun z : Circle => γ⁻¹ • u.τ z :=
    (cont_act (γ⁻¹).val).comp cu
  have cd : Continuous fun z : Circle => gap a (γ⁻¹ • u.τ z) :=
    ((continuous_coe.comp cg).sub continuous_const).norm
  simp only [fits,ofPred_and,ofPred_exists,ofPred_or]
  refine IsOpen.inter (isOpen_iUnion fun d => ?_)
    ((isOpen_lt cd continuous_const).union (isOpen_lt continuous_const u.q.continuous))
  exact isOpen_const.inter (isOpen_inner.preimage ((cont_act d).comp cg))

lemma decorate (s : Stops) (h : Lambda l) (lift : CanLift l H) (hH : 0 ≤ H)
    (hY : r + s.toll ≤ Y) (y1 : 1 ≤ Y)
    {δ : ℝ} (hδ : 0 < δ)
    (u : Disk l H r (δ/2) a v)
    (b : CompactRegion) (hv : ‖(v : ℂ) - (b.val : ℂ)‖ ≤ exp (-H)) :
    ∃ p, ∃ t : ReturnDisk l s.S H Y δ a b p, t.τ 0 = v := by
  have local_fit (z) : ∃ γ, ∀ᶠ w in 𝓝 z, fits s u w γ := by
    obtain ⟨γ,hγ⟩ := fits_exists s h lift hH u z
    exact ⟨γ,(fits_open s u γ).mem_nhds hγ⟩
  obtain ⟨g,c,q,fg,fit,loc,qn,qh,qi⟩ :=
    taper circleMeasure (fits s u) local_fit Y (δ/2)
      (one_pos.trans_le y1) (half_pos hδ)
  let p : BoundaryRotation Deck := ⟨c,g,fg,loc⟩
  have pay (z) := s.pay hY (u.bound z) (p.g z) (fit z).1
  let Q := u.q + q
  have le_u (z) : u.q z ≤ Q z := le_add_of_nonneg_right (qn z)
  have smooth z (hz : p.a z ≠ 1) : Y ≤ Q z :=
    (qh z hz).trans (le_add_of_nonneg_left (u.nonneg z))
  have int (q : C(Circle,ℝ)) : Integrable q circleMeasure :=
    q.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mean : (∫ z, Q z ∂circleMeasure) ≤ δ := by
    change (∫ z, u.q z + q z ∂circleMeasure) ≤ _
    rw [integral_add (int _) (int _)]
    linarith only [qi,u.mean]
  refine ⟨p,{
    τ := u.τ
    hol := u.hol
    center := by rwa [u.center]
    size := fun z => (pay z).1
    tile := fun z => (pay z).2
    q := Q
    nonneg := fun z => (u.nonneg z).trans (le_u z)
    mean := mean
    good := ?_
    smooth := smooth
    avoids := u.avoid
    near := fun z hz => u.hit z (((le_u z).trans_lt hz).trans (by norm_num))
    analytic := comp_upper u.hol (lambda_an h)
  },u.center⟩
  intro z hz
  have good := (fit z).2.resolve_right ((le_u z).trans_lt hz).asymm
  refine ⟨?_,good.le⟩
  by_contra e
  linarith only [smooth z e,hz,y1]

lemma choose_start (x y : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    ∃ w : ℂ, ‖w - y‖ ≤ r ∧ r ≤ ‖w - x‖ := by
  rcases le_total x.re y.re with h|h
  · refine ⟨y + r, by simp [abs_of_nonneg hr], le_trans ?_ (Complex.re_le_norm _)⟩
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re]
    linarith only [h]
  · refine ⟨y + (-↑r), by simp [abs_of_nonneg hr], ?_⟩
    rw [norm_sub_rev]
    apply le_trans _ (Complex.re_le_norm _)
    simp only [Complex.sub_re,Complex.add_re,Complex.neg_re,Complex.ofReal_re]
    linarith only [h]

lemma yes (s : Stops) (h : Lambda l)
    (lift : CanLift l H) (hH : 0 ≤ H)
    (hY : r + s.toll ≤ Y) (y1 : 1 ≤ Y)
    {δ : ℝ} (hδ : 0 < δ)
    (make : ∀ (a : CompactRegion), ∀ v ∈ apron,
      exp (-3*H) ≤ ‖l v - l a‖ → Nonempty (Disk l H r (δ/2) a v)) :
    HasReturnDisks l s.S H Y δ := by
  have trip (a b : CompactRegion) (w : ℂ) (hw : ‖w - l b‖ ≤ exp (-2*H))
      (hd : exp (-3*H) ≤ ‖w - l a‖) :
      ∃ p, ∃ t : ReturnDisk l s.S H Y δ a b p, l (t.τ 0) = w := by
    obtain ⟨v,hv,e,near⟩ := lift b w hw
    obtain ⟨u⟩ := make a v hv (by rwa [e])
    obtain ⟨p,t,c⟩ := decorate s h lift hH hY y1 hδ u b near.le
    exact ⟨p,t,by rwa [c]⟩
  refine ⟨trip,fun a b => ?_⟩
  obtain ⟨w,hw,hd⟩ := choose_start (l a) (l b) (exp (-2*H)) (exp_pos _).le
  obtain ⟨p,t,-⟩ := trip a b w hw ((exp_le_exp.mpr (by linarith only [hH])).trans hd)
  exact ⟨p,⟨t.toTileReturn⟩⟩

public theorem of_estimates : DiskReturn.StoppingDisks → ReturnDisksAtScale := by
  intro well l h
  obtain ⟨s⟩ := stops
  refine ⟨s.S,s.finite,s.one,fun δ hδ => ?_⟩
  obtain ⟨R,-,make⟩ := disks well h _ (half_pos hδ)
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((ev_canLift h).and make)
  obtain ⟨L,l1,lT,lR⟩ :=
    ((eventually_ge_atTop 1).and
      ((eventually_ge_atTop T).and (eventually_ge_atTop (R+s.toll)))).exists
  refine ⟨L,l1,fun H hH Y hY => ?_⟩
  have h1 := l1.trans hH
  have h0 := zero_le_one.trans h1
  have y1 := (show 1 ≤ L * H from one_le_mul_of_one_le_of_one_le l1 h1).trans hY
  obtain ⟨lift,makeH⟩ := hT H (lT.trans hH)
  refine yes s h lift h0 ?_ y1 hδ makeH
  calc
    R * H + s.toll ≤ (R + s.toll) * H := by
      rw [add_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right s.nonneg h1)
    _ ≤ L * H := mul_le_mul_of_nonneg_right lR h0
    _ ≤ Y := hY

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Travel
