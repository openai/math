module

public import OAI.NumberTheory.Langlands.Probe.Stamp
public import OAI.NumberTheory.Langlands.Probe.Meshes

/-!
# Integer mesh prices: forecasts
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory

variable {ι : Type}

/-- Translate parameters by real shifts. -/
def slide (z : ι → ℂ) (s : ι → ℝ) : ι → ℂ :=
  fun i => z i + s i

lemma slide_zero (z : ι → ℂ) : slide z 0 = z := by
  ext; simp [slide]

@[simp] lemma slide_im (z : ι → ℂ) (s : ι → ℝ) (i) : (slide z s i).im = (z i).im := by
  simp [slide]

lemma slide_upper {z : ι → ℂ} (hz : z ∈ upper) (s : ι → ℝ) : slide z s ∈ upper :=
  fun i => by rw [slide_im]; exact hz i

/-- Shift used for slack surveys, by one more than the dimension. -/
def drift (d : ι → ℕ) : ι → ℝ := fun i => (d i : ℝ) + 1

/-- Distance from one side of the box. This is used as phase toll. -/
def toll [Fintype ι] (j : ι → ℤ) : ℝ := ∑ i, (j i : ℝ)

lemma box_zero {d : ι → ℕ} {j : ι → ℤ} :
    j ∈ box d 0 ↔ ∀ i, 0 ≤ j i ∧ j i ≤ d i := by
  simp [box]

lemma zero_mem_box_zero (d : ι → ℕ) : 0 ∈ box d 0 :=
  box_zero.mpr fun _ => ⟨le_rfl, Int.natCast_nonneg ..⟩

lemma toll_nonneg [Fintype ι] {d : ι → ℕ} {j : ι → ℤ} (h : j ∈ box d 0) :
    0 ≤ toll j :=
  Finset.sum_nonneg fun i _ => by exact_mod_cast (box_zero.mp h i).1

lemma toll_zero [Fintype ι] : toll (0 : ι → ℤ) = 0 := by simp [toll]

/-- Compact normalized range for a parameter and a box address. -/
def Temperate (z : ι → ℂ) (x : ι → ℤ) (R : ℝ) : Prop :=
  Near z x R ∧ ∀ i, (z i).im⁻¹ ≤ R

/-- Positive cost schedule. -/
structure TollRate where
  cost : ℝ → ℝ
  pos : ∀ R, 0 < cost R

variable {C A : TriCat.{0}} [Fintype ι]

/-- Forward box phase estimates for tolled boxes. The levels being read are
`x+j` for Low and `x-j` for Ge; add distance from the anchor x to the phase
allowance. The comparison angle is taken one unit *behind* the anchor,
in the direction opposite to the box. -/
structure Issue (d : ι → ℕ) (Γ : (ι → ℤ) → C ⥤ A) (P : Price A) (V : Price C)
    (zm zp : ι → ℂ) : Prop where
  ge {p X} (x) {j} (hj : j ∈ box d 0) : V.Ge p X →
    P.Ge (p - right d zm (realInt (x+1)) - toll j) ((Γ (x-j)).obj X)
  low {p X} (x) {j} (hj : j ∈ box d 0) : V.Low p X →
    P.Low (p + left d zp (realInt (x-1)) + toll j) ((Γ (x+j)).obj X)


/-- Recovery from tolled boxes. -/
structure Redeem (d : ι → ℕ) (Γ : (ι → ℤ) → C ⥤ A) (P : Price A) (V : Price C)
    (z : ι → ℂ) : Prop where
  ge {p X} (x) : (∀ j ∈ box d 0, P.Ge (p - toll j) ((Γ (x-j)).obj X)) →
    V.Ge (p - left d z (realInt x)) X
  low {p X} (x) : (∀ j ∈ box d 0, P.Low (p + toll j) ((Γ (x+j)).obj X)) →
    V.Low (p + right d z (realInt x)) X

/-- Mass schedule between the box price and its coefficients. -/
structure Meter (d : ι → ℕ) (Γ : (ι → ℤ) → C ⥤ A) (P : Price A) (V : Price C)
    (z : ι → ℂ) (r : TollRate) : Prop where
  eval {x R} (h : Temperate z x R) (X) : P.mass ((Γ x).obj X) ≤ r.cost R * V.mass X
  recover {x R} (h : Temperate z x R) (X) {e : ℝ} (he : 0 ≤ e) :
    (∀ y ∈ box d x, P.mass ((Γ y).obj X) ≤ e) → V.mass X ≤ r.cost R * e

/-- Euler-polynomial pricing on the integer mesh. -/
structure Banner (d : ι → ℕ) (Γ : (ι → ℤ) → C ⥤ A) (P : Price A)
    (V : (ι → ℂ) → Price C) : Prop where
  exact (x) : TriCat.Exact (Γ x)
  complete (z) : (V z).Complete
  continuousOn : ContinuousOn V upper
  charge (X) : Stamp d Int.cast (fun x => P.Z ((Γ x).obj X)) upper (fun z => (V z).Z X)


/-- A *forward* mesh model. May include slack via real shifts. At `s = 0`
this is the integer analogue of a View; at `s = drift d`, just requires
enough to compare to the integer prices at high heights. -/
structure Survey (d : ι → ℕ) (Γ : (ι → ℤ) → C ⥤ A) (P : Price A)
    (V : (ι → ℂ) → Price C) (s : ι → ℝ) : Prop extends Banner d Γ P V where
  issue {z} (hz : z ∈ upper) : Issue d Γ P (V z) (slide z (-s)) (slide z s)
  eval_mass {z} (hz : z ∈ upper) (x) :
    ∃ K : ℝ, 0 < K ∧ ∀ X, P.mass ((Γ x).obj X) ≤ K * (V z).mass X

/-- A mesh model. The integer analogue of Model, with costs. -/
structure Forecast (d : ι → ℕ) (Γ : (ι → ℤ) → C ⥤ A) (P : Price A)
    (V : (ι → ℂ) → Price C) (r : TollRate) : Prop extends Banner d Γ P V where
  issue {z} (hz : z ∈ upper) : Issue d Γ P (V z) z z
  redeem {z} (hz : z ∈ upper) : Redeem d Γ P (V z) z
  meter {z} (hz : z ∈ upper) : Meter d Γ P (V z) z r

/-- The analogue of Priced, with cost schedule r. -/
def Forecasted (d : ι → ℕ) (Γ : (ι → ℤ) → C ⥤ A) (r : TollRate) : Prop :=
  ∀ P : {p : Price A // p.Complete}, ∃ V, Forecast d Γ P.val V r

namespace Forecasted


variable {d : ι → ℕ} {Γ : (ι → ℤ) → C ⥤ A} {r : TollRate}
  (h : Forecasted d Γ r) (P : {p : Price A // p.Complete})

/-- Choice of forecast prices. -/
def price : (ι → ℂ) → Price C := (h P).choose

lemma forecast : Forecast d Γ P.val (h.price P) r := (h P).choose_spec

/-- Price with completeness. -/
def run (z : ι → ℂ) : {p : Price C // p.Complete} :=
  ⟨h.price P z, (h.forecast P).complete z⟩

end Forecasted

variable {d : ι → ℕ} {Γ : (ι → ℤ) → C ⥤ A} {r : TollRate} {P : Price A}

lemma exists_temperate (z : ι → ℂ) (x) : ∃ R, Temperate z x R := by
  obtain ⟨R,h⟩ := (Set.finite_range
    (fun i => max (max |(z i).re + x i| (z i).im) (z i).im⁻¹)).bddAbove
  have b (i) : (|(z i).re + x i| ≤ R ∧ (z i).im ≤ R) ∧ (z i).im⁻¹ ≤ R := by
    rw [← max_le_iff, ← max_le_iff]
    exact h ⟨i,rfl⟩
  exact ⟨R,fun i => (b i).1, fun i => (b i).2⟩

lemma Forecast.survey {V} (h : Forecast d Γ P V r) : Survey d Γ P V 0 where
  toBanner := h.toBanner
  issue hz := by rw [neg_zero, slide_zero]; exact h.issue hz
  eval_mass {z} hz x := by
    obtain ⟨R, b⟩ := exists_temperate z x
    exact ⟨_, r.pos R, (h.meter hz).eval b⟩


namespace Forecast

variable {V} (h : Forecast d Γ P V r) {z} (hz : z ∈ upper)
include h hz

lemma eval_mass (x) :
    ∃ K : ℝ, 0 < K ∧ ∀ X, P.mass ((Γ x).obj X) ≤ K * (V z).mass X :=
  h.survey.eval_mass hz x

lemma recover_mass (x) :
    ∃ K : ℝ, 0 < K ∧ ∀ X e, 0 ≤ e → (∀ y ∈ box d x, P.mass ((Γ y).obj X) ≤ e) →
      (V z).mass X ≤ K * e := by
  obtain ⟨R,b⟩ := exists_temperate z x
  exact ⟨_, r.pos R, fun X _ => (h.meter hz).recover b X⟩

lemma eval_ge {p X} (x) (g : (V z).Ge p X) :
    P.Ge (p - right d z (realInt (x+1))) ((Γ x).obj X) := by
  simpa only [toll_zero, sub_zero] using (h.issue hz).ge x (zero_mem_box_zero d) g

lemma eval_low {p X} (x) (g : (V z).Low p X) :
    P.Low (p + left d z (realInt (x-1))) ((Γ x).obj X) := by
  simpa only [toll_zero, add_zero] using (h.issue hz).low x (zero_mem_box_zero d) g

end Forecast
end OAI.NumberTheory.Langlands.Probe
