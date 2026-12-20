module
public import OAI.NumberTheory.RankCircuits.Crystal.Sole
public import OAI.NumberTheory.RankCircuits.Crystal.Round
public import OAI.NumberTheory.RankCircuits.Crystal.Burst

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA Igneous ScaleSeq Growth

open scoped Foggy

abbrev FlareUp := fixed Burst

@[internal] def Ore (b : FlareUp) : Obj := ★(b.Order)
@[internal] def primePower (b : FlareUp) : ℝˢ := ★(b.q)
@[internal] def normRoot (b : FlareUp) : ℝˢ := hsqrt (primePower b)
@[internal] def gen (b : FlareUp) : Ore b := ★(b.gen)

variable {b : FlareUp}

instance : Zero (Ore b) := ⟨★(0)⟩
instance : One (Ore b) := ⟨★(1)⟩
instance : Neg (Ore b) := ⟨fun x => ★(-x)⟩
instance : Add (Ore b) := ⟨fun x y => ★(x+y)⟩
instance : Mul (Ore b) := ⟨fun x y => ★(x*y)⟩
instance : Sub (Ore b) := ⟨fun x y => ★(x-y)⟩
instance : Star (Ore b) := ⟨fun x => ★(star x)⟩
instance : SMul ℤˢ (Ore b) := ⟨fun k x => ★(k • x)⟩

@[internal] def coin (x : Ore b) : ℂˢ := ★(b.cast x)
@[internal] def bulk (x : Ore b) : ℕˢ := ★(b.size x)

lemma bulk_eq (x : Ore b) : (bulk x : ℝˢ) = hnorm (coin x) ^ 2 := by
  standardize; exact Burst.size_real ..

lemma gen_norm (b) : hnorm (coin (gen b)) = normRoot b := by
  standardize; rw [Burst.cast_gen, Burst.root_norm]

lemma coin_sub (x y : Ore b) : coin (x-y) = coin x - coin y := by standardize; simp
lemma coin_neg (x : Ore b) : coin (-x) = -coin x := by standardize; simp
lemma coin_smul (k : ℤˢ) (x : Ore b) : coin (k • x) = k * coin x := by standardize; simp
lemma coin_one (b) : coin (1 : Ore b) = 1 := by standardize; simp

@[scoped trop_trigger primePower] lemma primePower_pos (b) : 1 ≤ primePower b := by
  standardize; exact_mod_cast Nat.succ_le_of_lt b.q_pos
@[scoped trop_trigger normRoot] lemma normRoot_pos (b) :
    0 < normRoot b ∧ normRoot b ^ 2 = primePower b := by
  unfold normRoot; trop

@[trop_unfold] abbrev chink := Q 1000000

@[trop_unfold] def Flashes (b : FlareUp) (u : ℝˢ) : Prop :=
  0 < u ∧ primePower b ≼ₐ[shoeScale] 1 ∧
  primePower b * u / anchorFreq =ₐ[chink] 1

@[internal] def freq (u : ℝˢ) (r : Hy Bool) : ℝˢ :=
  if r = std true then u else anchorFreq

@[internal] def rayOre (b : FlareUp) (r : Hy Bool) : Ore b :=
  if r = std true then gen b else 1

/-- Shear, positive slant convention. Applied *negatively* for spatial push. -/
@[internal] def slantOre (b : FlareUp) (u : ℝˢ) (r : Hy Bool) (z : ℝˢ) : Ore b :=
  shearAmount (freq u r) z • rayOre b r

lemma slantOre_zero (b u r) : slantOre b u r 0 = 0 := by
  standardize; simp

@[internal] def strandRatio (b : FlareUp) (u : ℝˢ) (r : Hy Bool) : ℂˢ :=
  ((hsqrt (freq u r) / hsqrt anchorFreq : ℝˢ) : ℂˢ) * coin (rayOre b r)

variable {u : ℝˢ} {r : Hy Bool}

lemma strandRatio_main (b u r) (h : r ≠ std true) : strandRatio b u r = 1 := by
  simp [strandRatio, freq, rayOre, h, coin_one, div_self (show hsqrt anchorFreq ≠ 0 by trop)]

lemma Flashes.ray_size (h : Flashes b u) (r) :
    hnorm (coin (rayOre b r)) ≼ₐ[shoeScale] 1 := by
  unfold rayOre; split
  · rw [gen_norm]; trop
  · rw [coin_one]; trop

@[trop_unfold] def Tinsel (x : ℂˢ) : Prop := hnorm x =ₐ[chink] 1

lemma Tinsel.of_sq {x} (h : Tinsel (x*x)) : Tinsel x := by
  trop +ring [(hnorm x - 1)*(hnorm x + 1)]

lemma Tinsel.inv {x} (h : Tinsel x) : Tinsel x⁻¹ := by
  have : (hnorm x)⁻¹ * hnorm x = 1 := inv_mul_cancel₀ (by trop)
  trop +ring [(hnorm x)⁻¹ * (hnorm x - 1)]

lemma Tinsel.mul {x y} (h : Tinsel x) (k : Tinsel y) : Tinsel (x*y) := by
  trop +ring [hnorm x * (hnorm y - 1)]

lemma Flashes.ratio (h : Flashes b u) (r) : Tinsel (strandRatio b u r) := by
  by_cases e : r = std true
  · refine Tinsel.of_sq ?_
    rw [Tinsel, Foggy.mul, ← sq, strandRatio, Foggy.mul, Foggy.real,
      mul_pow, sq_abs, div_pow, freq, rayOre, ite_eq_left e, ite_eq_left e, gen_norm,
      (normRoot_pos b).2, show hsqrt u ^ 2 = u by trop,
      show hsqrt anchorFreq ^ 2 = anchorFreq by trop,
      show u / anchorFreq * primePower b = primePower b * u / anchorFreq by ring]
    exact h.2.2
  · rw [strandRatio_main _ _ _ e]; trop

/-- Diagonal correcting the slant ratio π·√(u/R). -/
@[internal] def tulle (x : ℂˢ) : PlaneV :=
  ★(![(Complex.sqrt x)⁻¹, Complex.sqrt x])

lemma tulle_v (x) : tulle x 1 * tulle x 1 = x := by
  standardize
  change x ^ (2:ℂ)⁻¹ * x ^ (2:ℂ)⁻¹ = x
  by_cases e : x=0
  · rw [e, Complex.zero_cpow (by norm_num), mul_zero]
  · rw [← Complex.cpow_add _ _ e]
    norm_num

lemma tulle_h (x) : tulle x 0 = (tulle x 1)⁻¹ := by standardize; rfl

lemma tulle_ratio (x) : tulle x 1 / tulle x 0 = x := by
  rw [tulle_h, div_inv_eq_mul, tulle_v]

lemma Tinsel.tulle_arg {x} (h : Tinsel x) (i) : Tinsel (tulle x i) := by
  have v : Tinsel (tulle x 1) := .of_sq (by rwa [tulle_v])
  rcases legs_cases i with rfl|rfl
  · rw [tulle_h]; exact v.inv
  · exact v

@[internal] def lace (b : FlareUp) (u : ℝˢ) (r : Hy Bool) :=
  tulle (strandRatio b u r)

lemma lace_main (b u i) : lace b u (std false) i = 1 := by
  rw [lace, strandRatio_main _ _ _ (by simp)]
  standardize; fin_cases i <;> simp

lemma Flashes.tinsel (h : Flashes b u) (r i) : Tinsel (lace b u r i) :=
  (h.ratio _).tulle_arg _

lemma Flashes.strand (h : Flashes b u) (r s) : Strand s (lace b u r) := by
  intro i; trop [h.tinsel r i]

lemma Flashes.lace_pair (h : Flashes b u) (r) :
    lace b u r 0 * lace b u r 1 = 1 := by
  rw [lace, tulle_h]
  exact inv_mul_cancel₀ ((h.strand r 1).ne 1)

lemma round_slant (x z) :
    |(1 / reach) * shearAmount x z - (hsqrt x / hsqrt anchorFreq) * z|
      ≤ 1 / reach := by
  have e : (hsqrt x / hsqrt anchorFreq) * z =
      (1 / reach) * (z * (shearBase * hsqrt x)) := by
    unfold reach
    have : 0 < shearBase := by trop
    field_simp
  rw [e, ← mul_sub, abs_mul, abs_of_pos (by trop : 0 < 1/reach)]
  refine mul_le_of_le_one_right (by trop) ?_
  standardize
  rw [abs_of_nonpos (sub_nonpos.mpr (Int.floor_le _)), neg_sub]
  exact (Int.fract_lt_one _).le

lemma Flashes.slant_near (h : Flashes b u) {z : ℝˢ} (hz : |z| ≤ shoeScale) (r) :
    NearSide shoeScale (lasting 1 / lasting 0 * coin (slantOre b u r z))
      (lace b u r 1 / lace b u r 0 * z) := by
  rw [lasting_apply, lasting_apply, span_h, span_v, lace, tulle_ratio,
    slantOre, coin_smul]
  refine ⟨by trop [h.ratio r], ?_⟩
  have val := round_slant (freq u r) z
  rw [← mul_assoc, strandRatio, mul_right_comm _ _ (z:ℂˢ), ← sub_mul,
    ← hcOfReal_div, ← hcOfReal_hintCast, ← hcOfReal_mul, ← hcOfReal_mul, ← hcOfReal_sub]
  trop [h.ray_size r]

lemma Flashes.slant_mesh (h : Flashes b u) {z : ℝˢ} (hz : |z| ≤ shoeScale) (r) :
    Mesh shoeScale
      (wrap lasting lasting (slant (coin (slantOre b u r z))))
      (wrap (lace b u r) (lace b u r) (slant z)) := by
  rw [wrap_slant lasting_strand.ne, wrap_slant (h.strand r 1).ne]
  exact .slant (h.slant_near hz r)

lemma Flashes.slant_inv_mesh (h : Flashes b u) {z : ℝˢ} (hz : |z| ≤ shoeScale) (r) :
    Mesh shoeScale
      (wrap lasting lasting (slant (-coin (slantOre b u r z))))
      (wrap (lace b u r) (lace b u r) (slant (-(z:ℂˢ)))) := by
  rw [wrap_slant lasting_strand.ne, wrap_slant (h.strand r 1).ne, mul_neg, mul_neg]
  exact .slant (h.slant_near hz r).neg

/-! Foot's determinant-one target, before and after applying lasting stretch. -/

@[internal] def silken (b : FlareUp) (u : ℝˢ) (f : Foot) : PlaneM :=
  wrap (lace b u (src f)) (lace b u (dst f)) (silver f)

@[internal] def satin (b : FlareUp) (u : ℝˢ) (f : Foot) : PlaneM :=
  wrap (recipV lasting) (recipV lasting) (silken b u f)

lemma wrap_satin (b u f) :
    wrap lasting lasting (satin b u f) = silken b u f :=
  wrap_cancel lasting_strand.ne lasting_strand.ne

structure Tour (f : Foot) (c : Clocks) (z : ℝˢ) (d : Clocks) (w : ℝˢ) : Prop where
  fits : Fits f c z d w
  room : Room c z
  room' : Room d w

variable {f : Foot} {c d : Clocks} {z w : ℝˢ}

lemma Tour.silken_mesh (t : Tour f c z d w) (h : Flashes b u) :
    Mesh shoeScale (silken b u f) (silken b u f) :=
  (t.fits.silver t.room t.room').wrap (h.strand _ _) (h.strand _ _)

lemma Tour.satin_mesh (t : Tour f c z d w) (h : Flashes b u) :
    Mesh shearBase (satin b u f) (satin b u f) :=
  ((t.silken_mesh h).grow (by trop)).wrap lasting_strand.recip lasting_strand.recip

lemma Fits.satin_det (t : Fits f c z d w) (h : Flashes b u) :
    hdet (satin b u f) = 1 := by
  rw [satin, wrap_det, div_self
    (mul_ne_zero (lasting_strand.recip.ne _) (lasting_strand.recip.ne _)),
    silken, wrap_det, h.lace_pair, h.lace_pair,
    Deck.silver, det_incM, t.1]
  simp

end OAI.NumberTheory.RankCircuits.Crystal.Deck
