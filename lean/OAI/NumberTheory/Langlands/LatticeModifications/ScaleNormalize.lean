module

public import OAI.NumberTheory.Langlands.LatticeModifications.Film.Boxes
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Encore
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Show

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

/-!
# Normalized price testing

`RateTag`-cap estimates are convenient shorthand. Here is a
harness testing at all prices normalized in scaled units; thus,
e.g., the continuous-weight completion backs finite-price estimates
in their ordinary senses too.
-/

namespace Film
open Lab
variable {ι : Type} {L : Lab ι}

lemma Box.reprice {y z x l m a} (b : Box L y 1 z x l m a) {r : ℝ} (hr : 0 < r) :
    Box L y r z x l m (a * (1/(r+1))) := by
  have p : 0 < r+1 := by positivity
  have h : L.NN (im z) := b.ok
  have e : L.Le ((1/(r+1)) • im z) (im z) := by
    simpa using h.le_smul (show 1/(r+1) ≤ 1 from (div_le_iff₀ p).mpr (by linarith))
  refine ⟨mul_pos b.unit (by positivity),b.aspect,b.ok, ?_,b.point,?_⟩
  · rw [mul_comm a,mul_smul]
    exact (b.lower.smul (by positivity)).trans e
  intro t ht
  have g := (b.asks t ht).smul_abs
    (show |r/(r+1)| ≤ 1 by rw [abs_of_pos (by positivity)]; exact (div_le_iff₀ p).mpr (by linarith))
  rw [← mul_smul,one_smul,
    show r/(r+1) * (a*1) = a * (1/(r+1)) * r by ring] at g
  exact g

end Film

namespace Wall.Ordnance
open _root_.Filter Lab Collapse Film

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]
    {q : Counter S σ}

/-- `n` further derivatives, aspect `m`. A full priced polynomial;
testing these derivatives at point x and price z in a range charged
through scale a, aperture base 1.

Normalized for order j: e.g. test in units of
mass divided by a^(j+n). -/
structure ReadingRoom (q : Counter S σ) (D n : ℕ) (m : ℝ) (j : ℕ)
    extends Rated q where
  dim_eq : dim = D
  z : q.desk.ι → ℂ
  x : q.desk.ι → ℂ
  l : List (q.desk.ι → ℝ)
  steps : l.length = n
  a : ℝ
  box : PriceBox q z x l 1 m a
  factor : ℂ
  normalized : ‖factor‖ * mass z ≤ a ^ (j+n)

variable {D n : ℕ} {m : ℝ} {j : ℕ}
namespace ReadingRoom
variable (b : ReadingRoom q D n m j)

def sample := b.toPaper.meter (b.factor • runeAt b.x b.l)

theorem sample_cap {t : RateTag} (ht : t.j = j) {r} (hr : 0 < r) :
    b.sample.Cap t r (rateCap t n D r m (1/(r+1))) := by
  have pa := b.box.unit
  have p := box_iff.mpr ((box_iff.mp b.box).reprice hr)
  intro s hs
  have k := b.cap p t s hs
  rw [scaled_cap, ht, b.steps, b.dim_eq] at k
  let K := rateCap t n D r m (1/(r+1))
  have nn : 0 ≤ K := div_nonneg (rate_nonneg ..) (by positivity)
  change ‖b.factor • (b.toPaper.meter (runeAt b.x b.l)).eval s‖ ≤ K
  rw [norm_smul]
  calc
    _ ≤ ‖b.factor‖ * (K / b.a ^ (j+n) * b.mass b.z) :=
      mul_le_mul_of_nonneg_left k (norm_nonneg _)
    _ = K * ((‖b.factor‖ * b.mass b.z) / b.a ^ (j+n)) := by ring
    _ ≤ K := mul_le_of_le_one_right nn (by
      rw [div_le_one (by positivity)]
      exact b.normalized)

end ReadingRoom

theorem closing_reading {b : A.ChartBook σ} {u : Ultrafilter b.Spot}
    (hi : (u : Filter b.Spot) ≤ b.season)
    (h : ∀ᶠ s in (u : Filter b.Spot), ∃ v : ReadingRoom (b.q s.rig) D n m j, s.meter = v.sample) :
    ChartBook.Closing j u :=
  ⟨hi,fun _ e _ p => ⟨_,h.mono (fun _ ⟨v,hv⟩ => hv.symm ▸ v.sample_cap e p)⟩⟩

end Wall.Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications
