module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Surface
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Crop
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Lift
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Factor

/-!
# Finishing grid implementations

* Completes the code lemmas.
* Baker: take the maximal sub-ribbon that still fits after sliding.
  Run out to the full band using natural identifications on the
  low and high complements. This respects every smaller ribbon
  since slides commute with growth. Also read off exact digit
  formulas by looking at how the complements move.
* Specialization of our rounded shear to scalar registers and
  the small-entropy residual ingredient for that gate.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit

public theorem CodeFacts.of_prerequisites : CodeFacts where
  law := {
    mono := Cube.imono
    compact := Cube.icompact
    near_one := Cube.near_identity
    one := Cube.ione
    translation := Cube.translate
    integral := Cube.iintegral
    perm := Cube.iperm
    trans := Cube.itrans
    symm := Cube.isymm
    reindex := Cube.ireindex
    prod := Cube.iprod
    power := Cube.ipower
    lift := Cube.ilift
  }

/-! ### Baker ribbons -/

namespace Cube
open LabelChart

variable {ι : Type} {i j : ι} {c : ι → ℤ}

structure Stroke (i j : ι) (c : ι → ℤ) : Prop where
  hi : c i = 1
  hj : c j = -1
  hk : ∀ k, k ≠ i → k ≠ j → c k = 0

namespace Stroke

variable (s : Stroke i j c)
include s

lemma ne : i ≠ j := fun e => by
  have := s.hi
  rw [e,s.hj] at this
  contradiction

variable [DecidableEq ι] {n : ℕ}

lemma val_eq (k) : c k = (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
  by_cases h : k = i
  · simp [h,s.ne,s.hi]
  by_cases g : k = j
  · simp [g,s.ne.symm,s.hj]
  simp [h,g,s.hk _ h g]

omit [DecidableEq ι] in
lemma fits_pos {B : DigitBand ι} (h : B ≤ radial n) (k : B.shift c ≤ radial n) :
    0 < n := by
  have lo : -(n:ℤ) ≤ (B i).lo := (h i).1
  have hi : (B i).hi + c i ≤ n := (k i).2
  have := s.hi
  have := (B i).le
  omega

structure Lane (i j : ι) (n : ℕ) (B : DigitBand ι) : Prop where
  lo (k) : (B k).lo = -n + if k = j then 1 else 0
  hi (k) : (B k).hi = n - if k = i then 1 else 0

omit s

lemma lane (i j : ι) (hn : 0 < n) : ∃ B, Lane i j n B :=
  ⟨fun k => ⟨-n + if k = j then 1 else 0, n - if k = i then 1 else 0, by omega⟩,
    fun _ => rfl, fun _ => rfl⟩

variable {B : DigitBand ι}

include s in
lemma out (h : Lane i j n B) : Lane j i n (B.shift c) where
  lo k := by rw [DigitBand.shift_apply,Region.shift_lo,h.lo,s.val_eq]; abel
  hi k := by rw [DigitBand.shift_apply,Region.shift_hi,h.hi,s.val_eq]; abel

include s in
lemma max_lane (h : Lane i j n B) {C : DigitBand ι} (a : C ≤ radial n)
    (d : C.shift c ≤ radial n) : C ≤ B := by
  intro k
  have p := a k
  have q := d k
  simp only [Region.le_iff,radial_apply,DigitBand.shift_apply,
    Region.radius_lo,Region.radius_hi,Region.shift_lo,Region.shift_hi,s.val_eq] at p q
  rw [Region.le_iff,h.lo,h.hi]
  have := s.ne
  split_ifs at * <;> first | omega | exact absurd (by grind) s.ne

lemma Lane.fits (h : Lane i j n B) : B ≤ radial n := by
  intro k
  rw [Region.le_iff,h.lo,h.hi,radial_apply,Region.radius_lo,Region.radius_hi]
  omega

lemma Lane.foot (h : Lane i j n B) (k) :
    ((radial n).low B.lo k).len = if k = j then 1 else 0 := by
  rw [foot_len h.fits,h.lo,radial_apply,Region.radius_lo]
  split <;> omega

lemma Lane.head (h : Lane i j n B) (k) :
    ((radial n).high B.hi k).len = if k = i then 1 else 0 := by
  rw [head_len h.fits,h.hi,radial_apply,Region.radius_hi]
  split <;> omega

local notation "b" => Digit.val
variable [Digit]

lemma vanishes {J : Region} (h : J.len = 0) (x : Word J) : x.val = 0 := by
  rw [(Word.tiny h).allEq x 0,ZMod.val_zero]

def radixSide (n : ℕ) := b ^ (2*n-1)

lemma Lane.contents (h : Lane i j n B) (ne : i ≠ j) (a x z) :
    let y := enclose h.fits (a,x,z)
    (y i).val = (x i).val + radixSide n * (z i).val ∧
    (y j).val = (a j).val + b * (x j).val ∧
    (∀ k, k ≠ i → k ≠ j → (y k).val = (x k).val) ∧
    (x i).val < radixSide n ∧ (a j).val < b := by
  have el : (B i).len = 2*n-1 := by
    have := (B i).len_int
    rw [h.hi,h.lo,ite_eq_left rfl,ite_eq_right ne] at this
    omega
  have low {k} (g : k ≠ j) : (a k).val = 0 :=
    vanishes ((h.foot _).trans (ite_eq_right g)) _
  have high {k} (g : k ≠ i) : (z k).val = 0 :=
    vanishes ((h.head _).trans (ite_eq_right g)) _
  dsimp only
  refine ⟨?_,?_,fun k g f => ?_, (ZMod.val_lt (x i)).trans_le ?_,
    (ZMod.val_lt (a j)).trans_le ?_⟩
  · rw [enclose_val,low ne,h.foot,ite_eq_right ne,pow_zero,zero_add,one_mul]
    congr 2
    rw [el]
    rfl
  · rw [enclose_val,high ne.symm,mul_zero,add_zero]
    congr 2
    rw [h.foot,ite_eq_left rfl,pow_one]
  · rw [enclose_val,high g,low f,mul_zero,add_zero,h.foot,ite_eq_right f,pow_zero,one_mul,zero_add]
  · exact le_of_eq (congrArg _ el)
  · rw [h.foot,ite_eq_left rfl,pow_one]

/-! The two slot vectors relabel along the swap, and central content slides.
Formulas for all output digits and action on all stages. -/

def BakedDigits (i j : ι) (p : Equiv.Perm (box ι n)) : Prop :=
  ∀ x, (p x i).val = (x i).val % radixSide n * b + (x j).val % b ∧
    (p x j).val = (x j).val / b + (x i).val / radixSide n * radixSide n ∧
    ∀ k, k ≠ i → k ≠ j → p x k = x k

include s

omit [Digit] in
lemma foot_match (h : Lane i j n B) (k) :
    ((radial n).low B.lo (Equiv.swap i j k)).len =
      ((radial n).low (B.shift c).lo k).len := by
  rw [h.foot,(s.out h).foot]
  simp only [← Equiv.eq_symm_apply,Equiv.symm_swap,Equiv.swap_apply_right]

omit [Digit] in
lemma head_match (h : Lane i j n B) (k) :
    ((radial n).high B.hi (Equiv.swap i j k)).len =
      ((radial n).high (B.shift c).hi k).len := by
  rw [h.head,(s.out h).head]
  simp only [← Equiv.eq_symm_apply,Equiv.symm_swap,Equiv.swap_apply_left]

def moveBand (h : Lane i j n B) : Equiv.Perm (box ι n) :=
  send h.fits (s.out h).fits
    (lengthEquiv _ (s.foot_match h))
    (B.slide c).toEquiv
    (lengthEquiv _ (s.head_match h))

lemma move_digits (h : Lane i j n B) : BakedDigits i j (s.moveBand h) := by
  intro y
  obtain ⟨⟨a,x,z⟩,rfl⟩ := (enclose h.fits).surjective y
  obtain ⟨ui,uj,rest,ltx,lta⟩ := h.contents s.ne a x z
  obtain ⟨vj,vi,same,_⟩ := (s.out h).contents s.ne.symm
    (lengthEquiv _ (s.foot_match h) a)
    ((B.slide c).toEquiv x)
    (lengthEquiv _ (s.head_match h) z)
  rw [moveBand,send_apply,vi,vj,ui,uj,lengthEquiv_val,lengthEquiv_val,
    Equiv.swap_apply_left,Equiv.swap_apply_right,slide_value,slide_value]
  refine ⟨?_,?_,fun k ki kj => ?_⟩
  · rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lta,
      Nat.mod_eq_of_lt ltx,add_comm,mul_comm b]
  · rw [Nat.add_mul_div_left _ _ Digit.prime.pos,
      Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt ltx),
      Nat.div_eq_of_lt lta,Nat.div_eq_of_lt ltx,zero_add,zero_add,mul_comm]
  · apply ZMod.val_injective
    rw [same k kj ki,rest k ki kj,slide_value]

lemma move_stage [Fintype ι] [DigitBand.CropLaw] (h : Lane i j n B)
    {A : Arena} [A.FlagInterpolation] [A.Fold] (t : Therm)
    {C : DigitBand ι} (a : C ≤ radial n) (d : C.shift c ≤ radial n) (x : A (Labels C)) :
    run (s.moveBand h) (DigitBand.grow t a x) =
      DigitBand.grow t d (run (C.slide c).toEquiv x) := by
  rw [← DigitBand.grow_grow t (s.max_lane h a d) h.fits,moveBand,run_send,grow_slide,
    DigitBand.grow_grow]

/-! ### Geometry of the baker map -/

omit s in
lemma bake_i (x : ι → ℝ) : clippedMesh i j x i = Int.fract (b * x i) := by simp [clippedMesh]

lemma bake_j (x : ι → ℝ) : clippedMesh i j x j = (b:ℝ)⁻¹ * (x j + key x i) := by
  simp [clippedMesh,s.ne.symm,key,div_eq_inv_mul]

omit s in
lemma bake_k (x : ι → ℝ) {k} (ki : k ≠ i) (kj : k ≠ j) : clippedMesh i j x k = x k := by
  simp [clippedMesh,ki,kj]

lemma bake_half {x : ι → ℝ} (hx : x ∈ half ι) : clippedMesh i j x ∈ half ι := by
  intro k
  rcases eq_or_ne k i with rfl | ki
  · rw [bake_i]
    exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  rcases eq_or_ne k j with rfl | kj
  · rw [s.bake_j]
    exact paste_mem (slot_ok (hx _)) (hx _)
  rw [bake_k _ ki kj]
  exact hx k

def scale (c : ι → ℤ) := Matrix.diagonal (fun k => tick (c k))

variable [Fintype ι]
open Matrix

lemma determinant : |(scale c).det| = 1 := by
  rw [scale,det_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨s.ne.symm,Finset.mem_univ j⟩),
    Finset.prod_eq_one]
  · rw [mul_one,← tick_add,s.hi,s.hj]; simp
  · simp only [Finset.mem_erase]
    rintro k ⟨kj,ki,_⟩
    rw [s.hk k ki kj,tick_zero]

lemma bake_linear {x y : ι → ℝ} (h : key x i = key y i) :
    clippedMesh i j x - clippedMesh i j y = scale c *ᵥ (x-y) := by
  funext k
  rw [scale,mulVec_diagonal,Pi.sub_apply,Pi.sub_apply]
  rcases eq_or_ne k i with rfl|ki
  · unfold key at h
    rw [bake_i,bake_i,Int.fract,Int.fract,h,s.hi,tick_one]
    ring
  rcases eq_or_ne k j with rfl|kj
  · rw [s.bake_j,s.bake_j,h,s.hj,tick_neg,tick_one]
    ring
  · rw [bake_k _ ki kj,bake_k _ ki kj,s.hk _ ki kj,tick_zero,one_mul]

lemma bake_model : Model (bars ι) (scale c) (clippedMesh i j) where
  maps _ hx := s.bake_half (off_half hx)
  inj := by
    intro x hx y hy e
    have read {z : ι → ℝ} (hz : z ∈ half ι) : key (clippedMesh i j z) j = key z i := by
      rw [key,s.bake_j]
      exact unslot _ (hz j)
    have same : key x i = key y i := by rw [← read (off_half hx),e,read (off_half hy)]
    apply sub_eq_zero.mp
    rw [← back s.determinant (x-y),linear_apply (g := scale c),← s.bake_linear same,e,
      sub_self,map_zero]
  affine _ hx _ hy p := s.bake_linear (congrFun (key_eq (off_half hx) (off_half hy) p) i)

lemma bake_tracks {p : Equiv.Perm (box ι n)} (d : 0 < n → BakedDigits i j p)
    (x : box ι n) :
    dist (p x).site (clippedMesh i j x.site) ≤ b * mesh n := by
  have hb : (1:ℝ) ≤ b := by exact_mod_cast Digit.prime.one_lt.le
  rcases n.eq_zero_or_pos with eq | hn
  · subst n
    simpa [mesh] using (dist_half (site_mem (p x)) (s.bake_half (site_mem x))).trans hb
  obtain ⟨hi,hj,hk⟩ := d hn x
  have pos := Digit.prime.pos
  have m : mesh n = 1 / ((b:ℝ) * radixSide n) := by
    unfold mesh radixSide
    rw [Nat.cast_pow,← pow_succ',Nat.sub_add_cancel (by omega),one_div]
  have rp : 0 < radixSide n := pow_pos pos _
  have src : b * x.site i = (x i).val / (radixSide n : ℝ) := by
    rw [site_eq,m]
    field_simp
  have small : ((x j).val % b : ℕ) * mesh n ≤ b * mesh n :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt _ pos).le) (mesh_pos n).le
  have nn := (mesh_pos n).le
  rw [dist_pi_le_iff (by positivity)]
  intro k
  rcases eq_or_ne k i with e | ki
  · rw [e,bake_i,src,Int.fract_div_natCast_eq_div_natCast_mod,Real.dist_eq,site_eq,hi,
      Nat.cast_add,Nat.cast_mul]
    convert small using 1
    refine (congrArg abs ?_).trans (abs_of_nonneg (by positivity))
    rw [m]; field_simp; ring
  rcases eq_or_ne k j with e | kj
  · rw [e,dist_comm,s.bake_j,key,src,Int.floor_div_natCast,Int.floor_natCast,
      ← Int.natCast_ediv,Int.cast_natCast,Real.dist_eq,site_eq,site_eq,hj,
      Nat.cast_add,Nat.cast_mul]
    refine le_trans (le_trans (le_of_eq ?_) (div_le_self ?_ hb)) small
    swap; · positivity
    refine (congrArg abs ?_).trans (abs_of_nonneg (by positivity))
    have dn : ((x j).val % b : ℕ) + (b:ℝ) * ((x j).val / b : ℕ) = (x j).val := by
      exact_mod_cast Nat.mod_add_div _ _
    rw [m,← dn]; field_simp; ring
  · rw [bake_k _ ki kj,site_eq,site_eq,hk _ ki kj,dist_self]
    positivity

lemma build_grid [DigitBand.CropLaw] (n : ℕ) :
    ∃ p : Equiv.Perm (box ι n), BakerGrid i j c p := by
  rcases n.eq_zero_or_pos with eq | hn
  · subst n
    exact ⟨Equiv.refl _,fun hn => False.elim (lt_irrefl _ hn),
      s.bake_tracks (fun hn => False.elim (lt_irrefl _ hn)),
      fun _ _ h k => False.elim (lt_irrefl _ (s.fits_pos h k))⟩
  · obtain ⟨B,h⟩ := lane i j hn
    exact ⟨_,fun _ => s.move_digits h,s.bake_tracks (fun _ => s.move_digits h),
      fun t _ a d => s.move_stage h t a d⟩

end Stroke
end Cube

public theorem BakerFacts.of_prerequisites [DigitBand.CropLaw] : BakerFacts where
  law := by
    intro
    constructor
    intro ι _ _ c i j hi hj hk
    have s : Cube.Stroke i j c := ⟨hi,hj,hk⟩
    obtain ⟨K,hK⟩ := (Cube.certify (ι := ι) (Cube.bars ι).card Digit.val Bond.Decays.zero).exists
    obtain ⟨L,hL,le⟩ := ((Cube.implement ι K).and (Filter.eventually_ge_atTop K)).exists
    refine ⟨s.determinant,L,Cube.bars ι,fun n => ?_⟩
    obtain ⟨p,hp⟩ := s.build_grid n
    have t := hK (p := p) s.bake_model le_rfl
      (.every le_rfl (fun x _ => hp.shadows_all x))
    exact ⟨p,hL s.determinant t,t.mono le,hp⟩

namespace StateSpace

/-! ### Scalar shear -/

open Cube
section
variable [Digit] {n : ℕ}

local notation "b" => (Digit.val : ℝ)

def sample (c : ℝ) (x : box Unit n) := c * (x ()).val
def res (c : ℝ) (x : box Unit n) := (round (sample c x) : ℝ) * (b^n)⁻¹ - c * x.xy ()

lemma res_small (c : ℝ) (x : box Unit n) : |res c x| ≤ (b^n)⁻¹ := by
  have xy : x.xy () = (b^n)⁻¹ * (x ()).val := by
    rw [Labels.xy_apply,Word.xy]
    simp
  have eq : res c x = -(sample c x - round (sample c x)) * (b^n)⁻¹ := by
    rw [res,xy,sample]; ring
  have pos := inv_pos.mpr (pow_pos bp n)
  rw [eq,abs_mul,abs_neg,abs_of_pos pos]
  exact mul_le_of_le_one_left pos.le ((abs_sub_round _).trans (by norm_num))

-- Physical coordinates mod one under translation by an integer step;
-- cf. frac_add in PeriodBounds.CuspComparison.QueryOperations for the addition law itself.
lemma circle_shear (c : ℝ) (x y : box Unit n) :
    modOne ((y + roundOne c x).xy ()) =
    modOne (y.xy () + (round (sample c x) : ℝ) * (b^n)⁻¹) := by
  let z := round (sample c x)
  have eq : modOne ((y + roundOne c x).site ()) =
      modOne (y.site () + z * mesh n) := by
    rw [modOne_site,Pi.add_apply,map_add,map_add,modOne_site]
    congr 1
    rw [pitch_mesh,mul_one_div]
    exact ZMod.toAddCircle_intCast (N := pitch n) z
  have scale : y.xy () + (z:ℝ) * (b^n)⁻¹ = b^n * (y.site () + z * mesh n) := by
    rw [xy_eq,Pi.smul_apply,smul_eq_mul,mul_add]
    congr 1
    rw [mesh,two_mul,pow_add]
    have := bp
    field_simp
  rw [scale,xy_eq,Pi.smul_apply,smul_eq_mul,← Nat.cast_pow]
  rw [← nsmul_eq_mul,← nsmul_eq_mul,map_nsmul,map_nsmul,eq]

end

lemma shorten_err {X Y R c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (e : ℝ) (he : |e| ≤ 1)
    (h : modOne R = modOne (Y + (c * X + e))) :
    ∃ r : Set.Icc (-5 : ℤ) 5, Int.fract R - Int.fract Y - c * Int.fract X =
        Int.fract (c * ⌊X⌋) + e + (r : ℤ) := by
  let u := Int.fract R - Int.fract Y - c * Int.fract X - Int.fract (c * ⌊X⌋) - e
  have zero : modOne u = 0 := by
    dsimp only [u]
    rw [map_sub,map_sub,map_sub,map_sub,modOne_fract,modOne_fract,modOne_fract,h,
      Int.fract,mul_sub,map_sub,map_add,map_add]
    abel
  obtain ⟨r,hr⟩ := (AddCircle.coe_eq_zero_iff 1).mp zero
  rw [zsmul_eq_mul,mul_one] at hr
  dsimp only [u] at hr
  have cz := mul_nonneg hc (Int.fract_nonneg X)
  have cz' := (mul_le_of_le_one_right hc (Int.fract_lt_one X).le).trans hc'
  obtain ⟨a,d⟩ := abs_le.mp he
  have rb : (-5:ℝ) ≤ r ∧ (r:ℝ) ≤ 5 := by
    constructor
    · linarith [Int.fract_nonneg R,Int.fract_lt_one Y,Int.fract_lt_one (c * ⌊X⌋)]
    · linarith [Int.fract_lt_one R,Int.fract_nonneg Y,Int.fract_nonneg (c * ⌊X⌋)]
  have rz : (-5:ℤ) ≤ r ∧ r ≤ 5 := by exact_mod_cast rb
  exact ⟨⟨r,rz⟩,by dsimp; linarith⟩

public theorem ShearOne.of_prerequisites : ShearOne where
  rounded_shear := by
    intro
    obtain ⟨K,hK⟩ := twill_codes (Unit ⊕ Unit) 1
    obtain ⟨L,hL⟩ := (implement (Unit ⊕ Unit) K).exists
    refine ⟨L,fun {c} hc h n => ?_⟩
    have ne : (Sum.inr () : Unit ⊕ Unit) ≠ Sum.inl () := by simp
    obtain ⟨det,_,w⟩ := hK ne ((abs_of_nonneg hc).trans_le h)
    convert hL det (w n c (by simpa using (mesh_pos n).le)) using 1
    · ext (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;>
        simp [Matrix.transvection,Matrix.single]
    · apply Equiv.ext
      intro x
      funext k
      rw [twill_apply,Pi.add_apply]
      rcases k with (⟨⟩|⟨⟩)
      · rw [Pi.single_eq_of_ne ne.symm,add_zero]; rfl
      · rw [Pi.single_eq_same]; rfl
  round_carry := by
    intro _ c hc hc' n
    refine ⟨res c,res_small _,fun x y => ?_⟩
    apply shorten_err hc hc'
    · refine (res_small _ _).trans (inv_le_one_of_one_le₀ ?_)
      exact one_le_pow₀ (by exact_mod_cast Digit.prime.one_lt.le)
    · rw [circle_shear,res]
      congr 1
      abel

end StateSpace

end OAI.NumberTheory.Transcendence.PeriodBounds
