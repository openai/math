module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Schedule
public import OAI.NumberTheory.Langlands.Body
import OAI.ArithmeticGeometry.Langlands.House.Cover
import OAI.NumberTheory.Langlands.Body.BodyEstimates

/-!
# Number-field boxes

Their doubling cost (also after pulling back by any additive map) is bounded
independently of the radius. Quantitative comparison at different radii.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open ArithmeticGeometry.Langlands Combinatorics.Langlands

open NumberField

variable {E : Type} [Field E] [NumberField E]
variable {R W : Type} [CommRing R] [AddCommGroup W]
variable {red : 𝓞 E →+* R} {r s : ℝ}

def rowDot {ι : Type} [Fintype ι] (r : ι → R) : (ι → R) →+ R :=
  AddMonoidHom.mk' (fun x => r ⬝ᵥ x) (dotProduct_add r)

lemma house_zero : house (0 : E) = 0 := by simp [house]

lemma house_neg (x : E) : house (-x) = house x := by simp [house]

namespace InBox

variable {x y : R}

lemma mono (hx : InBox red r x) (h : r ≤ s) : InBox red s x := by
  obtain ⟨z, hz, hz'⟩ := hx
  exact ⟨z, hz, hz'.trans h⟩

lemma zero (red : 𝓞 E →+* R) (hr : 0 ≤ r) : InBox red r 0 :=
  ⟨0, map_zero _, by simpa [house_zero]⟩

lemma add (hx : InBox red r x) (hy : InBox red s y) : InBox red (r+s) (x+y) := by
  obtain ⟨z, rfl, hz⟩ := hx
  obtain ⟨w, rfl, hw⟩ := hy
  exact ⟨z+w, map_add .., (house_add_le ..).trans (add_le_add hz hw)⟩

lemma neg (hx : InBox red r x) : InBox red r (-x) := by
  obtain ⟨z, rfl, hz⟩ := hx
  refine ⟨-z, map_neg .., ?_⟩
  exact (house_neg (z : E)).le.trans hz

lemma sub (hx : InBox red r x) (hy : InBox red s y) : InBox red (r+s) (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

lemma mul (hx : InBox red r x) (hy : InBox red s y) : InBox red (r*s) (x*y) := by
  obtain ⟨z, rfl, hz⟩ := hx
  obtain ⟨w, rfl, hw⟩ := hy
  exact ⟨z*w, map_mul .., (house_mul_le ..).trans
    (mul_le_mul hz hw (house_nonneg _) ((house_nonneg _).trans hz))⟩

lemma nsmul (hx : InBox red r x) (n : ℕ) : InBox red (n*r) (n • x) := by
  induction n with
  | zero => simpa using zero red (le_refl 0)
  | succ n ih => rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]; exact ih.add hx

end InBox

/-- Box preimage; radius taken nonnegative. -/
def box (red : 𝓞 E →+* R) (r : ℝ) (f : W →+ R) : Body W where
  carrier := {x | InBox red (max r 0) (f x)}
  zero_mem' := by simpa using InBox.zero red (le_max_right r 0)
  neg_mem' := by simpa using (fun {x} => InBox.neg (red := red) (r := max r 0) (x := f x))

variable {f : W →+ R}

lemma mem_box (hr : 0 ≤ r) (x : W) : x ∈ box red r f ↔ InBox red r (f x) := by
  change InBox _ _ _ ↔ _
  rw [max_eq_left hr]

lemma box_mono (h : r ≤ s) : box red r f ≤ box red s f :=
  fun _ hx => InBox.mono hx (max_le_max h le_rfl)

lemma add_box (hr : 0 ≤ r) (hs : 0 ≤ s) :
    box red r f + box red s f ≤ box red (r+s) f := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [mem_box (add_nonneg hr hs), map_add]
  exact ((mem_box hr _).mp hx).add ((mem_box hs _).mp hy)

lemma nsmul_box (hr : 0 ≤ r) (k : ℕ) : k • box red r f ≤ box red (k*r) f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact (add_le_add ih le_rfl).trans (add_box (by positivity) hr)

variable [Finite W]

lemma box_size (hr : 0 ≤ r) (red : 𝓞 E →+* R) (f : W →+ R)
    {k : ℝ} (hk : 0 ≤ k) :
    (box red (k*r) f).vol ≤
      Module.finrank ℚ E * Real.log (1 + 4*k) + (box red r f).vol := by
  rcases eq_or_lt_of_le hr with hr0 | hr0
  · subst r
    rw [mul_zero]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
  obtain ⟨s, -, hs, h⟩ := House.exists_net E (r/2) (2*k) (by positivity) (by positivity)

  rw [show 2*k*(r/2) = k*r by ring] at h
  let S (y : 𝓞 E) := {x | InBox red (r/2) (f x - red y)}
  have hS (y) : logSize (S y) ≤ (box red r f).vol := by
    rcases Set.eq_empty_or_nonempty (S y) with he | ⟨x,hx⟩
    · rw [he, logSize_empty]
      exact logSize_nonneg _
    change InBox _ _ _ at hx
    refine logSize_le_of_injOn (· - x) ?_ (fun _ _ _ _ h => sub_left_inj.mp h)
    intro w hw
    have hr' := (show InBox _ _ _ from hw).sub hx
    apply (mem_box hr _).mpr
    simpa only [map_sub, sub_sub_sub_cancel_right, add_halves] using hr'
  have hsub : (box red (k*r) f : Set W) ⊆ ⋃ y ∈ (s : Set (𝓞 E)), S y := by
    intro x hx
    obtain ⟨z, hz, hz'⟩ := (mem_box (mul_nonneg hk hr) x).mp hx
    obtain ⟨y, hy, hy'⟩ := h z hz'
    exact Set.mem_iUnion₂.mpr ⟨y, hy, z-y, by rw [map_sub, hz], hy'.le⟩
  have hsne : (s : Set (𝓞 E)).Nonempty := by
    obtain ⟨y,hy,-⟩ := h 0 ((house_zero (E := E)).le.trans (mul_nonneg hk hr))
    exact ⟨y,hy⟩
  refine (logSize_mono hsub).trans ((logSize_biUnion_le hsne S _ (fun y _ => hS y)
    s.finite_toSet).trans (add_le_add ?_ le_rfl))

  rw [logSize, Set.ncard_coe_finset, ← Real.log_pow]
  refine Real.log_le_log (by exact_mod_cast Finset.card_pos.mpr hsne) ?_
  simpa only [show 2 * (2 * k) = 4 * k by ring] using hs

lemma drift_box {A : Body W} (hr : 0 ≤ r) {k : ℝ} (hk : 0 ≤ k)
    (h : A ≤ box red (k*r) f) :
    A.drift (box red r f) ≤ Module.finrank ℚ E * Real.log (1 + 4*(k+1)) := by
  apply sub_le_iff_le_add.mpr
  refine le_trans ?_ (box_size hr red f (add_nonneg hk zero_le_one))
  rw [add_mul, one_mul]
  exact Body.vol_mono ((add_le_add h le_rfl).trans (add_box (mul_nonneg hk hr) hr))

lemma err_box (hr : 0 ≤ r) (red : 𝓞 E →+* R) (f : W →+ R) :
    (box red r f).err ≤ Module.finrank ℚ E * Real.log 9 := by
  rw [show (9 : ℝ) = 1 + 4*(1+1) by norm_num]
  exact drift_box hr zero_le_one (by rw [one_mul])

lemma gap_box (hr : 0 ≤ r) (red : 𝓞 E →+* R) (f : W →+ R)
    {k : ℝ} (hk : 1 ≤ k) :
    (box red (k*r) f).gap (box red r f) ≤
      Module.finrank ℚ E * Real.log (1 + 4*(k+1)) + Module.finrank ℚ E * Real.log 9 := by
  have hk0 := zero_le_one.trans hk
  exact add_le_add (drift_box hr hk0 le_rfl)
    ((Body.drift_le_err (box_mono <| le_mul_of_one_le_left hr hk)).trans
      (err_box (mul_nonneg hk0 hr) red f))

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
