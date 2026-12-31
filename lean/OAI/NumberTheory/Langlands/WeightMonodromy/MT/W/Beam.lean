module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Pilot
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Slide

/-!
# Beam profiles

Images can be signed; these represent proposed temperature floors
before cutoff and positive part. `Beam`s are the query profiles,
negative in energy at the vertex.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Analysis.Langlands.Square Filter

def rate (d : ℝ) : Image := fun x => d / radius x
def flat (t : ℝ) : Image := fun _ => t

def sharp (u : Profile) (s : ℝ) : Image := (fun x => u x.1) - rate s

inductive Beam : Image → Prop
  | sharp {u s} : Pilot u → 0 < s → Beam (sharp u s)
  | sup {f g} : Beam f → Beam g → Beam (f ⊔ g)

variable {u : Profile} {s d : ℝ} {f g : Image}

lemma rate_add (d t : ℝ) : rate (d+t) = rate d + rate t := funext fun _ => add_div ..

lemma rate_zero : rate 0 = 0 := funext fun _ => zero_div _

lemma rate_nonneg (h : 0 ≤ d) (x) : 0 ≤ rate d x := div_nonneg h (radius_pos x).le

lemma slide_rate (d c) : slide d (rate c) = rate (c / Real.exp d) := by
  ext; rw [slide_apply,rate,rate,radius_back,div_mul_eq_div_div]

lemma slide_sharp (u s d) : slide d (sharp u s) = sharp u (s / Real.exp d) :=
  congrArg (fun r : Image => (fun x => u x.1) - r) (slide_rate ..)

lemma sharp_sub (u s d) : sharp u s - rate d = sharp u (s+d) := by
  rw [sharp,sharp,rate_add,sub_add_eq_sub_sub]

lemma sharp_add (u s d) : sharp u s + flat d = sharp (u + fun _ => d) s :=
  funext fun _ => sub_add_eq_add_sub ..

lemma Beam.slide (h : Beam f) (d) : Beam (slide d f) := by
  induction h with
  | sharp hu hs => rw [slide_sharp]; exact .sharp hu (div_pos hs (Real.exp_pos _))
  | sup _ _ ih ik => exact ih.sup ik

lemma Beam.sub (h : Beam f) (hd : 0 ≤ d) : Beam (f - rate d) := by
  induction h with
  | sharp hu hs => rw [sharp_sub]; exact .sharp hu (by positivity)
  | sup _ _ ih ik => rw [sup_sub]; exact ih.sup ik

lemma Beam.add (h : Beam f) (d) : Beam (f + flat d) := by
  induction h with
  | sharp hu hs => rw [sharp_add]; exact .sharp (hu.add (.const _)) hs
  | sup _ _ ih ik => rw [sup_add]; exact ih.sup ik

variable (p : ℕ)

abbrev fee (i : ℕ) := i * Real.log p

def spread (i : ℕ) := slide (-(fee p i))

/-- Raw grade temperature: spread, cutoff and positive part. -/
def lit (R : ℝ) (f : Image) (i : ℕ) : Image :=
  {x | radius x ≤ R}.indicator (spread p i f ⊔ 0)

lemma lit_apply (R f i x) :
    lit p R f i x = if radius x ≤ R then max (spread p i f x) 0 else 0 := by
  split <;> simp_all [lit]

lemma lit_nonneg (R f i x) : 0 ≤ lit p R f i x := by rw [lit_apply]; split <;> simp

lemma lit_sup (R f g i) : lit p R (f ⊔ g) i = lit p R f i ⊔ lit p R g i := by
  ext x
  simp only [lit_apply,Pi.sup_apply]
  split
  · simp only [spread,slide,Pi.sup_apply]
    grind
  · simp

lemma lit_inf (R f g i) : lit p R (f ⊓ g) i = lit p R f i ⊓ lit p R g i := by
  ext x
  simp only [lit_apply,Pi.inf_apply]
  split
  · simp only [spread,slide,Pi.inf_apply]; grind
  · simp

lemma lit_zero (R i) : lit p R 0 i = 0 := by ext; simp [lit_apply,spread,slide]

lemma lit_pos (R f i) : lit p R (f ⊔ 0) i = lit p R f i := by
  rw [lit_sup,lit_zero]
  exact sup_eq_left.mpr (lit_nonneg p R f i)

lemma lit_sub_flat (R f i) (hd : 0 ≤ d) :
    lit p R (f - flat d) i = peel d (lit p R f i) := by
  ext
  simp only [peel, lit_apply,spread,slide,Pi.sub_apply,flat]
  split <;> grind

variable [Fact p.Prime]

lemma spread_rate (i d) : spread p i (rate d) = rate ((p:ℝ)^i*d) := by
  rw [spread,slide_rate,Real.exp_neg,div_inv_eq_mul,
    Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)),mul_comm d]

lemma lit_sub (R f i) (hd : 0 ≤ d) :
    lit p R (f - rate d) i = fade ((p:ℝ)^i*d) (lit p R f i) := by
  ext x
  rw [fade,lit_apply,lit_apply,
    show spread p i (f-rate d) = spread p i f - spread p i (rate d) from rfl,
    spread_rate,Pi.sub_apply,rate]
  have hv := div_nonneg (show 0 ≤ (p:ℝ)^i*d by positivity) (radius_pos x).le
  split <;> grind

lemma lit_sharp (R u s i) :
    lit p R (sharp u s) i = blade R u ((p:ℝ)^i*s) := by
  have : spread p i (sharp u s) = sharp u ((p:ℝ)^i*s) :=
    congrArg (fun r : Image => (fun x => u x.1) - r) (spread_rate ..)
  rw [lit, this]; rfl

variable {R : ℝ}

lemma eventual_permit (hu : Pilot u) (hs : 0 < s) (hr : 0 < R) :
    ∃ M, ∀ᶠ q in atTop, Permit R u M q s := by
  obtain ⟨C,h⟩ := hu.tap.bound
  refine ⟨max 1 C,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (max 1 C * R / s)]
    with q one score
  refine ⟨hr,hu,lt_of_lt_of_le zero_lt_one (le_max_left ..),
    fun a k => le_max_of_le_right ((le_abs_self _).trans (h a k)),one,?_⟩
  rw [← mul_div_assoc]
  exact (div_le_iff₀ (by positivity : 0 < q)).mpr ((div_le_iff₀' hs).mp score)

lemma Beam.frame (h : Beam f) (hr : 0 < R) (i) : Frame (lit p R f i) := by
  induction h with
  | @sharp u s hu hs =>
    have hp := Nat.Prime.pos (Fact.out : p.Prime)
    obtain ⟨_,k⟩ := eventual_permit hu (show 0 < (p:ℝ)^i*s by positivity) hr
    rw [lit_sharp]
    exact k.exists.choose_spec.mask.toFrame
  | sup _ _ ih ik => rw [lit_sup]; exact ih.sup ik

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
