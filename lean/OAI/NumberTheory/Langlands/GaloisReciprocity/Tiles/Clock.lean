module

public import OAI.Logic.Langlands.Pulse.Scope
public import OAI.NumberTheory.Langlands.UFrame.Real
public import OAI.NumberTheory.Langlands.UFrame.ScaleSnap

/-!
# Rate convention for the height argument

To compare responses to high accuracy we use `Pulse` hyperreals and
the scale representative modulo negligible errors.
`ink a` is this representative. It preserves order and addition;
on moderate elements it preserves multiplication too.

* `base`: scale. The geometry in a stage works with values of norm
  moderate (polynomial in `base`).
* `rate`: much larger than polynomial in `base`. Controls complexity
  of presentations: costs, ranges, energy, etc. Also the range used
  for sampling pressure responses.

The still larger scale `fuel` allows presenting inputs at a canonical budget,
for internal choices. It too will be small compared to a big gap exponential.

Thus a negligible error at scale rate is still negligible after
paying any polynomial in rate. We start with that accuracy in the
pressure and cost estimates; the ink calculation allows negligible
errors at scale base during the geometric argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands

open Logic.Langlands.Pulse UFrame

variable [Scope]

abbrev HR := uf.H ℝ

/-- Scales kept fixed during a geometric comparison. -/
class Clock where
  base : HR
  rate : HR
  fuel : HR
  large : Huge base
  rich : Huge rate
  between : PowerGap base rate
  flush : Huge fuel
  credit : PowerGap rate fuel

export Clock (base rate large rich between fuel flush credit)

variable [Clock]

/-- Representative of the germ modulo negligible errors. -/
def ink (x : ∀ [Tick], ℝ) : HR := trim base (glim x)

variable {x y : ∀ [Tick], ℝ}

lemma ink_gap (x : ∀ [Tick], ℝ) : Negligible base (glim x - ink x) := trim_gap _ _

lemma ink_zero : ink 0 = 0 := map_zero _

lemma ink_one : ink 1 = 1 := trim_one

lemma ink_std (a : ℝ) : ink a = uf.std a := trim_std _ _

lemma ink_le (h : glim x ≤ glim y) : ink x ≤ ink y := trim_mono base h

lemma ink_congr (h : glim x = glim y) : ink x = ink y := congrArg (trim base) h

lemma ink_eq_zero : ink x = 0 ↔ Negligible base (glim x) := trim_eq_zero

lemma ink_nonneg (h : 0 ≤ glim x) : 0 ≤ ink x := trim_nonneg h

lemma ink_ofNat (n : ℕ) [n.AtLeastTwo] : ink (ofNat(n)) = ofNat(n) := by
  rw [ink_std]; pulse; rfl

lemma ink_add (x y : ∀ [Tick], ℝ) : ink (x+y) = ink x + ink y :=
  map_add (trim base) (glim x) (glim y)

lemma ink_sub (x y : ∀ [Tick], ℝ) : ink (x-y) = ink x - ink y :=
  map_sub (trim base) (glim x) (glim y)

lemma ink_neg (x : ∀ [Tick], ℝ) : ink (-x) = -ink x :=
  map_neg (trim base) (glim x)

lemma ink_abs (x : ∀ [Tick], ℝ) : ink |x| = |ink x| := by
  have : glim |x| = |glim x| := by pulse; rfl
  rw [ink, this, trim_abs]; rfl

lemma ink_mul (hx : Moderate base (glim x)) (hy : Moderate base (glim y)) :
    ink (x*y) = ink x * ink y := trim_mul hx hy

lemma ink_pow (hx : Moderate base (glim x)) (n : ℕ) :
    ink (x^n) = ink x ^ n := by
  have : glim (x^n) = glim x ^ n := by pulse; rfl
  rw [ink, this, trim_pow hx]; rfl

lemma ink_two_mul (x : ∀ [Tick], ℝ) : ink (2*x) = 2 * ink x := by
  simpa only [two_mul] using ink_add x x

lemma ink_eq : ink x = ink y ↔ Negligible base (glim x - glim y) := trim_eq

lemma moderate_ink : Moderate base (ink x) ↔ Moderate base (glim x) := moderate_trim

/-! ### Uniform negligible errors

When all cells satisfy a comparison to negligible error,
one can bound that error uniformly. This is just the uniformity
principle, or selection of a nearly worst cell.
-/

universe u
variable {α : ∀ [Tick], Type u} [∀ [Tick], Nonempty α]

omit [Clock] in
/-- Uniform upper bound, up to arbitrary positive error. -/
lemma glim_near_max {f : ∀ [Tick], α → ℝ} {cap eps : ∀ [Tick], ℝ}
    (h : ∀ a : ∀ [Tick], α, glim (f a) ≤ glim cap) (p : 0 < glim eps) :
    ∃ a : ∀ [Tick], α, Often (∀ b, f b ≤ f a + eps) := by
  have h' : Often (∀ b, f b ≤ cap) := often_forall.mpr fun a => by pulse [h a]; exact id
  refine Often.choose (p := fun a => ∀ b, f b ≤ f a + eps) ?_
  pulse [h', p] with hc e
  have bdd : BddAbove (Set.range f) := ⟨cap, Set.forall_mem_range.mpr hc⟩
  obtain ⟨_, ⟨a,rfl⟩, ha⟩ := exists_lt_of_lt_csSup (Set.range_nonempty f)
    (sub_lt_self (sSup (Set.range f)) e)
  exact ⟨a, fun b => (le_csSup bdd (Set.mem_range_self b)).trans (sub_lt_iff_lt_add.mp ha).le⟩

lemma ink_rateInv : trim base rate⁻¹ = 0 :=
  trim_eq_zero.mpr ((negligible_inv rich.pos.ne').mpr between.not_moderate)

lemma ink_uniform {f : ∀ [Tick], α → ℝ} {cap : ∀ [Tick], ℝ}
    (h : ∀ a : ∀ [Tick], α, ink (f a) ≤ ink cap) :
    ∃ C : ∀ [Tick], ℝ, ink C ≤ ink cap ∧ Often (∀ a, f a ≤ C) := by
  obtain ⟨a, ha⟩ := glim_near_max (f := f) (cap := cap + 1) (eps := grep (rate⁻¹))
    (fun b => ((trim_mono base).reflect_lt (show ink (f b) < ink (cap + 1) from by
      rw [ink_add, ink_one]
      exact (h b).trans_lt (lt_add_one _))).le)
    (by rw [glim_grep]; exact inv_pos.mpr rich.pos)
  refine ⟨f a + grep (rate⁻¹), ?_, ha⟩
  have : ink (grep (rate⁻¹)) = 0 := by rw [ink, glim_grep, ink_rateInv]
  rw [ink_add, this, add_zero]
  exact h _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
