module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Venue
import OAI.Analysis.Langlands.Growth.Tropical
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Box partition on complementary ribbons

Given a box and one ribbon, take the box part on that ribbon;
also a covering band at each ranking. The low band coincides with
the part; the high band is a bit thicker than the part.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.BoxRibbon

open ArithmeticIntersections

open Real Tiles Tiles.Stage

variable {K : Sky}
variable (b : Pitch.Box) (r : Ribbon K)

def vol : ℝ := b.mass * b.age * b.band.lower

lemma vol_pos : 0 < vol b := mul_pos (mul_pos b.mass_pos b.pos) b.band.lower_pos

def band (s : Side) : Band where
  t := b.band.lo
  w := b.band.len
  m := match s with
    | .low => b.mass / r.D.factor
    | .high => 2 * b.band.lower * (b.mass / r.D.factor)

abbrev cover (s : Side) : Shape K := r.slot s (band b r s)

def part (t : Side) : Shape K := ⟨t,(cover b r .low).thick⟩

lemma len : b.band.len ≤ 1/10 := b.band.len_le.trans (by norm_num [Pitch.bandwidth])

lemma good (s : Side) : (band b r s).Good where
  wp := b.band.len_pos
  ws := len b
  mp := by
    have := div_pos b.mass_pos r.D.pos
    cases s
    · exact this
    · exact mul_pos (mul_pos (by norm_num) b.band.lower_pos) this

lemma times (s : Side) : (band b r s).times = b.band.region := by
  simp [Band.times,band,FBand.region,FBand.len]

lemma volume (s : Side) : (band b r s).vol s ≤ vol b := by
  cases s <;>
    simp only [Band.vol,Band.other,vol,band,Box.mass,FBand.lower,exp_neg] <;>
    tropical [r.D.ge, exp_pos b.band.lo, len b, b.band.len_pos, b.pos]

lemma fits {T : ℝ} (hb : FitsBox T b) (hT : 10 ≤ T) (s : Side) :
    FitsBand (4*T) (band b r s) where
  toGood := good b r s
  time := hb.time.trans (by linarith)
  width := (exp_le_exp.mpr (show -(4*T) ≤ -T by linarith)).trans hb.width
  mass := by
    have hi : log 2 ≤ 1 := (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have wf := log_nonpos b.band.len_pos.le ((len b).trans (by norm_num))
    have ws := log_le_log (exp_pos _) hb.width
    rw [log_exp] at ws
    have flo := log_nonneg r.D.ge
    have fhi := log_le_log r.D.pos r.D.le
    have base : |log (b.mass / r.D.factor)| ≤ 2*T+1 := by
      rw [log_div b.mass_pos.ne' r.D.pos.ne', Box.mass, log_mul b.pos.ne' b.band.len_pos.ne']
      exact abs_le.mpr ⟨by linarith [abs_le.mp hb.age],by linarith [abs_le.mp hb.age]⟩
    cases s
    · exact base.trans (by linarith)
    · simp only [band]
      rw [log_mul (mul_pos (by norm_num) b.band.lower_pos).ne'
          (div_pos b.mass_pos r.D.pos).ne',
        log_mul (by norm_num) b.band.lower_pos.ne', FBand.lower, log_exp, abs_le]
      constructor <;> linarith [abs_le.mp base, abs_le.mp hb.time,
        log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]

open scoped Classical in
lemma thickness (s : Side) (z : K.Z) :
    (cover b r s).thick z =
      if z.1.toAdd ∈ b.band.region ∧ z.2 ∈ r.carrier then
        match s with
        | .low => b.age
        | .high => 2 * exp (b.band.lo - z.1.toAdd) * b.age
      else 0 := by
  simp only [← times b r s, ← r.mem_support_iff]
  split
  next h =>
    rw [r.thick_of_mem (good b r s) _ h]
    have := r.D.pos
    have := b.band.len_pos
    cases s <;> simp [Band.coeff,band,Box.mass,FBand.lower,exp_sub,exp_neg] <;> field_simp
  next h => exact not_ne_iff.mp (mt (r.mem_support) h)

lemma compare (s t : Side) (z : K.Z) :
    (part b r t).thick z ≤ (cover b r s).thick z ∧
      (cover b r s).thick z ≤ 4 * (part b r t).thick z := by
  simp only [part, thickness]
  split
  next h =>
    have hi : exp (b.band.lo - z.1.toAdd) ≤ 1 :=
      exp_le_one_iff.mpr (sub_nonpos.mpr h.1.1.le)
    have lo : 1/2 ≤ exp (b.band.lo - z.1.toAdd) := by
      have := len b
      unfold FBand.len at this
      exact le_trans (by linarith [h.1.2]) (add_one_le_exp _)
    cases s <;> dsimp <;> constructor <;> nlinarith [b.pos]
  next => simp

lemma starts (s t : Side) : (part b r t).Starts (cover b r s) :=
  .of_forall fun z ↦ (compare b r s t z).1

open scoped Classical in
lemma box_thick (t : Side) (z : K.Z) :
    (Pitch.box K t b).thick z =
      if z.1.toAdd ∈ b.band.region then b.age else 0 := by
  simp [Pitch.box,Box.profile,Box.bar,Profile.coe_bar,Set.indicator,
    max_eq_left b.pos.le,FBand.region]

lemma mask (t : Side) : (part b r t).Mask (Pitch.box K t b) := by
  refine .of_forall fun z ↦ ?_
  simp only [box_thick,part,thickness]
  split
  next h => rw [ite_eq_left h.1]; exact fun _ ↦ rfl
  next => simp

variable {g : Bool → Ribbon K} (hg : (g false).carrier = (g true).carrierᶜ)
include hg

lemma thick_sum (t : Side) :
    (Pitch.box K t b).thick =
      (part b (g true) t).thick + (part b (g false) t).thick := by
  ext z
  change _ = (part b (g true) t).thick z + (part b (g false) t).thick z
  simp only [box_thick,part,thickness]
  split
  next ht =>
    by_cases h : z.2 ∈ (g true).carrier
    · have hn : z.2 ∉ (g false).carrier := by rw [hg]; exact not_not_intro h
      rw [ite_eq_left ⟨ht,h⟩, ite_eq_right (fun e ↦ hn e.2), add_zero]
    · have hn : z.2 ∈ (g false).carrier := by rw [hg]; exact h
      rw [ite_eq_right (fun e ↦ h e.2), ite_eq_left ⟨ht,hn⟩, zero_add]
  next ht => rw [ite_eq_right (fun e ↦ ht e.1), ite_eq_right (fun e ↦ ht e.1), zero_add]

lemma partition (t : Side) : (Pitch.box K t b).Partition (fun i ↦ part b (g i) t) where
  side _ := rfl
  mask _ := mask ..
  ae := .of_forall fun z ↦ by rw [thick_sum b hg, Fintype.sum_bool]; rfl

omit hg

variable {S : Static} {c : Tempo}
variable {F : Surface K S} {C : Climate S}

def rate (c : Tempo) (R : ℝ) := ((1+R)/b.band.len)^c.m

lemma band_rate (s : Side) (R : ℝ) : c.rate (band b r s) R = rate b c R := rfl

section one

variable {f : Frame c K} (h : Setup F C f)
include h

lemma regular (t : Side) : (part b f.ribbon t).Regular := h.reg (good b _ .low) .low

lemma energy (t : Side) : (part b f.ribbon t).energy ≤ vol b * rate b c 0 :=
  (h.good.energy .low _ (good b _ .low)).2.trans
    (mul_le_mul_of_nonneg_right (volume _ _ _) (c.rate_pos (good ..) le_rfl).le)

lemma mass_prod (s : Side) :
    (cover b f.ribbon s).mass * (cover b f.ribbon s).otherMass ≤ 2 * vol b := by
  let I := band b f.ribbon s
  have hI : I.Good := good ..
  change (f.X s I).mass * (f.X s I).otherMass ≤ _
  rw [h.mass hI]
  calc
    _ ≤ I.m * (2 * I.other s) :=
        mul_le_mul_of_nonneg_left (h.good.pooled.other hI s) hI.mp.le
    _ = 2 * I.vol s := by unfold Band.vol; ring
    _ ≤ _ := by gcongr; exact volume ..

lemma moment (t : Side) :
    (part b f.ribbon t).thick.moment ≤ 2 * b.band.lower * b.mass := by
  apply (h.good.pooled.other (good b _ .low) .low).trans
  simp only [Band.other,band,FBand.lower]
  tropical [b.mass_pos, exp_pos b.band.lo, f.ribbon.D.ge]

end one

variable {f : Bool → Frame c K}
    (hf : (f false).ribbon.carrier = (f true).ribbon.carrierᶜ)
    (h : ∀ i, Setup F C (f i))

include h hf

lemma box_regular (t : Side) : (Pitch.box K t b).Regular := by
  rw [Shape.Regular, thick_sum b (g := fun i ↦ (f i).ribbon) hf]
  exact (h true).ready.energy.regular_add (regular b (h _) _) (regular b (h _) _)

lemma box_prod (t : Side) :
    (Pitch.box K t b).mass * (Pitch.box K t b).otherMass ≤ vol b := by
  have e : (Pitch.box K t b).mass * (Pitch.box K t b).otherMass =
      (Pitch.box K t b).thick.mass * (Pitch.box K t b).thick.moment := by
    cases t; rfl; exact mul_comm ..
  rw [e, show (Pitch.box K t b).thick.mass = b.mass from b.mass_profile,
    thick_sum b (g := fun i ↦ (f i).ribbon) hf,
    Profile.moment_add]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (moment b (h _) _) (moment b (h _) _)) b.mass_pos.le).trans ?_
  tropical unfold [vol,Box.mass] [len b, b.band.len_pos, b.band.lower_pos, b.pos]

omit h hf

lemma price_bound (h : c.Big) {k : ℕ} (hk : c.k ≤ k) {R : ℝ} (hr : 0 ≤ R) :
    vol b * rate b c R ^ 100000 ≤ price k R b := by
  refine mul_le_mul_of_nonneg_left ?_ (vol_pos b).le
  rw [rate, ← pow_mul]
  apply pow_le_pow_right₀
  · rw [le_div_iff₀ b.band.len_pos]; linarith [len b]
  · tropical unfold [Tempo.M] [hk, c.cast_k, h.start]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.BoxRibbon
