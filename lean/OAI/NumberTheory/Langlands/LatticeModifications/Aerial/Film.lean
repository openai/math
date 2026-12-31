module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtRate
public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial

/-!
# Pictures through a fixed width with bounded slope

Besides width, keep a bound on profile normalized by the rank unit.
Not quantitative regularity/information about microscopic representatives
of *all* finite-length subobjects: this is an extra hypothesis on the cut.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Aerial

open scoped Ac Topology
open Filter Depths

universe u

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)]

abbrev Frames (X : Aerial C) (v : Viewport U) :=
  ∀ i, Sb (X.bus v i)

variable (X : Aerial C) (v : Viewport U)

def Rated (h r : ℝ) (x : X.Frames v) :=
  ∀ᶠ i in U.f, AtRate (v.width i * h) (X.unit i * r) (x i)

def Gloss (h r : ℝ) (a : X.Pic v) :=
  ∃ x, (X.sound v).Shows x a ∧ X.Rated v h r x

def Film (h : ℝ) (a : X.Pic v) :=
  ∃ r, X.Gloss v h r a

variable {X v} {h h' r s : ℝ} {x y : X.Frames v} {a b : X.Pic v}

namespace Rated

omit [Serre.Available.{u}] in
lemma mono (hx : X.Rated v h r x) (hh : h ≤ h') (hrs : r ≤ s) :
    X.Rated v h' s x :=
  Eventually.mono hx (fun i hi => hi.mono
    (mul_le_mul_of_nonneg_left hh (v.width_pos i).le)
    (mul_le_mul_of_nonneg_left hrs (X.unit_pos i).le))

variable [∀ i, LocalCore (C i)]

lemma shows_capture (hx : X.Rated v h r x) :
    (X.sound v).Shows x ((X.sound v).capture x) := by
  apply Sound.shows_capture
  refine ⟨max h 0 * r, ?_⟩
  filter_upwards [hx] with i hi
  refine hi.bound.trans_eq ?_
  change _ = _ * (v.width i * X.unit i)
  rw [show max (v.width i * h) 0 = v.width i * max h 0 by
    rw [mul_max_of_nonneg _ _ (v.width_pos i).le, mul_zero]]
  ring

omit [Serre.Available.{u}]

lemma sup (hx : X.Rated v h r x) (hy : X.Rated v h s y) :
    X.Rated v h (r+s) (x ⊔ y) := by
  filter_upwards [hx, hy] with i hi gi
  rw [mul_add]
  exact hi.sup gi

lemma nonneg (hx : X.Rated v h r x) : 0 ≤ r := by
  obtain ⟨i, hi⟩ := Eventually.exists hx
  exact nonneg_of_mul_nonneg_right hi.nonneg (X.unit_pos _)

lemma lower (hx : X.Rated v h r x) (t : ℝ) :
    X.Rated v h r (fun i => (tau (v.width i * t) _).push (x i)) := by
  filter_upwards [hx] with i hi
  exact hi.push _

lemma bot : X.Rated v h 0 ⊥ :=
  Eventually.of_forall fun _ => by rw [mul_zero]; exact AtRate.bot

end Rated

lemma Gloss.mono (ha : X.Gloss v h r a) (hh : h ≤ h') (hrs : r ≤ s) :
    X.Gloss v h' s a := by
  obtain ⟨x, e, hx⟩ := ha
  exact ⟨x, e, hx.mono hh hrs⟩

lemma Gloss.film (ha : X.Gloss v h r a) : X.Film v h a := ⟨_, ha⟩

lemma Film.mono (ha : X.Film v h a) (hh : h ≤ h') : X.Film v h' a := by
  obtain ⟨_, e⟩ := ha
  exact (e.mono hh le_rfl).film

variable [∀ i, LocalCore (C i)]

namespace Gloss

lemma nonneg (ha : X.Gloss v h r a) : 0 ≤ r := by
  obtain ⟨_, -, hx⟩ := ha
  exact hx.nonneg

lemma sup (ha : X.Gloss v h r a) (hb : X.Gloss v h s b) :
    X.Gloss v h (r+s) (a ⊔ b) := by
  obtain ⟨x, e, hx⟩ := ha
  obtain ⟨y, f, hy⟩ := hb
  exact ⟨_, e.sup f, hx.sup hy⟩

lemma sub (ha : X.Gloss v h r a) (hb : b ≤ a) : X.Gloss v h r b := by
  obtain ⟨x, e, hx⟩ := ha
  obtain ⟨y, f⟩ := (X.sound v).exists_shows b
  have ef := e.inf f
  rw [inf_eq_right.mpr hb] at ef
  refine ⟨_, ef, ?_⟩
  filter_upwards [hx] with i hi
  exact hi.sub inf_le_left

lemma lower (ha : X.Gloss v h r a) (t : ℝ) : X.Gloss v h r (lower t a) := by
  obtain ⟨x, e, hx⟩ := ha
  exact ⟨_, e.lower _, hx.lower _⟩

lemma bot : X.Gloss v h 0 ⊥ :=
  ⟨⊥, Sound.shows_bot _, Rated.bot⟩

end Gloss

namespace Film

lemma sub (ha : X.Film v h a) (hb : b ≤ a) : X.Film v h b := by
  obtain ⟨_, e⟩ := ha
  exact (e.sub hb).film

lemma sup (ha : X.Film v h a) (hb : X.Film v h b) : X.Film v h (a ⊔ b) := by
  obtain ⟨_, e⟩ := ha
  obtain ⟨_, f⟩ := hb
  exact (e.sup f).film

lemma lower (ha : X.Film v h a) (t : ℝ) : X.Film v h (lower t a) := by
  obtain ⟨_, e⟩ := ha
  exact (e.lower t).film

lemma bot : X.Film v h ⊥ := Gloss.bot.film

end Film

end OAI.NumberTheory.Langlands.LatticeModifications.Aerial
