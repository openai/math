module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Steps
public import OAI.NumberTheory.Langlands.FundamentalCurve.LCQBasic

/-!
# The dense Gaussian steps

Real and imaginary parts in the rational step ring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Steps

variable {R S : Type} [CommRing R] [CommRing S]

def ofLCQ : LCQ R →+* Steps (PrimeSpectrum R) where
  toFun a := ⟨⟨fun p => a p, (a.isLocallyConstant.comp (fun q => (q:ℂ))).continuous⟩,
    lc (a.isLocallyConstant.comp (fun q => (q:ℂ)))⟩
  map_one' := Subtype.ext <| ContinuousMap.ext fun _ => Rat.cast_one
  map_mul' _ _ := Subtype.ext <| ContinuousMap.ext fun _ => Rat.cast_mul _ _
  map_zero' := Subtype.ext <| ContinuousMap.ext fun _ => Rat.cast_zero
  map_add' _ _ := Subtype.ext <| ContinuousMap.ext fun _ => Rat.cast_add _ _

@[simp] theorem ofLCQ_apply (a : LCQ R) (p) : (ofLCQ a).val p = a p := rfl

theorem ofLCQ_natural (f : R →+* S) (a : LCQ R) :
    map ⟨_,PrimeSpectrum.continuous_comap f⟩ (ofLCQ a) = ofLCQ (LCQ.map f a) := rfl

theorem star_ofLCQ (a : LCQ R) : star (ofLCQ a) = ofLCQ a :=
  Subtype.ext <| ContinuousMap.ext fun _ => map_ratCast (starRingEnd ℂ) _

variable (R) in
def gauss : LCQ R × LCQ R →ₗ[ℚ] Steps (PrimeSpectrum R) where
  toFun p := ofLCQ p.1 + Complex.I • ofLCQ p.2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]; abel
  map_smul' q x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_rat_smul, RingHom.id_apply, smul_add]
    rw [smul_comm _ q]

@[simp] theorem gauss_fst (a : LCQ R) : gauss R (a,0) = ofLCQ a := by simp [gauss]
@[simp] theorem gauss_snd (a : LCQ R) : gauss R (0,a) = Complex.I • ofLCQ a := by simp [gauss]

theorem gauss_apply (p : LCQ R × LCQ R) (x) :
    (gauss R p).val x = p.1 x + Complex.I * p.2 x := rfl

theorem le_norm_gauss (p : LCQ R × LCQ R) : ‖p‖ ≤ ‖gauss R p‖ := by
  rw [Prod.norm_def, max_le_iff]
  constructor
  · rw [LCQ.norm_le _ (norm_nonneg _)]
    intro x
    apply le_trans _ ((gauss R p).val.norm_coe_le_norm x)
    apply le_trans _ (Complex.abs_re_le_norm _)
    simp [gauss_apply, ← Rat.norm_cast_real, Real.norm_eq_abs]
  · rw [LCQ.norm_le _ (norm_nonneg _)]
    intro x
    apply le_trans _ ((gauss R p).val.norm_coe_le_norm x)
    apply le_trans _ (Complex.abs_im_le_norm _)
    simp [gauss_apply, ← Rat.norm_cast_real, Real.norm_eq_abs]

theorem dense_gauss : DenseRange (gauss R) := by
  intro a
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨b,lb,db⟩ := Metric.mem_closure_iff.mp ((mem_iff _).mp a.property) _ (half_pos hε)
  change IsLocallyConstant b at lb
  have h (x : ℝ) := (Rat.denseRange_cast (𝕜 := ℝ)).exists_dist_lt x (half_pos (half_pos hε))
  choose q hq using h
  let r : LCQ R := .mk _ (lb.comp fun z => q z.re)
  let i : LCQ R := .mk _ (lb.comp fun z => q z.im)
  refine ⟨gauss R (r,i), Set.mem_range_self _, ?_⟩
  change dist a.val (gauss R (r,i)).val < ε
  apply (dist_triangle _ b _).trans_lt
  apply lt_of_lt_of_eq _ (add_halves ε)
  apply add_lt_add db ((ContinuousMap.dist_lt_iff (half_pos hε)).mpr _)
  intro x
  rw [gauss_apply, dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  apply lt_of_lt_of_eq _ (add_halves _)
  simpa [r,i, Function.comp_apply, Real.dist_eq] using
    add_lt_add (hq (b x).re) (hq (b x).im)

end OAI.NumberTheory.Langlands.FundamentalCurve.Steps
