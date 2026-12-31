module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vent.Lamp
public import OAI.NumberTheory.Langlands.BlochKato.Assay.SceneFit
import OAI.NumberTheory.Langlands.BlochKato.AssaySplit
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.BlochKato.PhaseScript
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
import OAI.NumberTheory.Langlands.BlochKato.FamilyBasic
import OAI.NumberTheory.Langlands.Surplus

/-!
# Single-script assays: per-stage accounting
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vent

open BlochKato Assay Lab EN _root_.MeasureTheory Filter TimeGroup
open scoped Topology RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {B : Surface G} {E : Engine B} {A : Lab finiteKit}
    {V : Type}

namespace Lamp
variable (L : Lamp E A V)

private lemma axis_zero (j k) : (L.pad.axis j k).axis = 0 := by
  funext i p z a b
  simp [pad, Script.axis]

lemma cost_pay : E.cost L.pad.plan = L.pay := by
  have h k : L.pad.plan.cell k = ⟨L.script, 0⟩ := Act.ext ((add_zero _).trans (add_zero _)) rfl
  unfold Engine.cost
  simp only [h, Lottery.avg_const, pay]

lemma pt (x : V) : L.chart.pt x = L.point x := by
  exact push_unitProd _

lemma passive : ∃ z, L.pad.plan.rig =
    E.remote.push L.chart.e (E.remote.tens z 0) := by
  refine ⟨0, ?_⟩
  funext j p
  exact (push_unitProd 0).symm


namespace Valid
variable [NormedAddCommGroup V] {L} {S : Scene} {C : ℝ} (h : L.Valid S C)
include h

lemma plan : L.pad.plan.Valid where
  rel := h.valid
  axis j k := Script.Valid.zero
  relOnly := h.only
  axisOnly j k := by
    change Script.axisOnly 0 j = (0 : Script B.D A)
    funext a b
    simp [Script.axisOnly]

lemma fits : S.Fits C L.pad L.log where
  rel := h.band
  axis j k q _ := by rw [axis_zero]; exact ⟨rfl,rfl⟩
  bdd_rel z := (h.sat z).le.trans (h.bound z)
  bdd_axis j k q z := by
    let := h.sound.cone
    rw [axis_zero]
    change dist ((0 : Tone A).state E.X) 0 ≤ _
    rw [Tone.state_zero, dist_self]
    exact (norm_nonneg _).trans (h.bound 1)

lemma entry : Entry E L.pad L.log S C :=
  ⟨h.sound.toCoreLaw, h.plan, h.fits⟩

lemma Jaxis (j k x q z) : E.Jaxis j (L.pad.axis j k) x q z = 0 := by
  rw [Engine.Jaxis, axis_zero]
  exact (h.sound.axis j q).zero_right ..

lemma val (j x) :
    (E.obj L.pad.plan).side j x = (E.free A).side j x + E.ordinary L.pad.plan j x := by
  have hz : E.remote.value j L.pad.plan.rig x = 0 := (h.sound.remote_test j).value_nil x
  rw [h.sound.side_val h.plan, Engine.extra, hz, zero_add]

lemma horizontal (x) :
    (E.obj L.pad.plan).h x = (E.free A).h x + ∫ z, L.J x z ∂(S.μ G) := by
  refine (h.val false x).trans ?_
  rw [h.entry.read]
  simp only [Scene.coeff, Bool.false_eq_true, ↓reduceIte, one_mul, h.Jaxis, integral_zero,
    Finset.sum_const_zero, Lottery.avg_const, add_zero]
  rfl

lemma integrable_J (x) : Integrable (L.J x) (S.μ G) := by
  have hr : Measure.QuasiMeasurePreserving id (S.μ G) (kappa G) :=
    ⟨measurable_id, by
      rw [Measure.map_id]
      exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self⟩
  exact (h.entry.rel.pull hr).int x

lemma lip (x y) :
    ∀ᵐ z ∂(kappa G), |L.J x z - L.J y z| ≤ dist x y * ‖L.glow z‖ := by
  filter_upwards [h.sound.rel.lip x y] with z hz
  rw [← h.sat]
  exact hz _ (h.valid.rel_good z)

lemma free_horizontal {x} {b}
    (hs : ((E.free A).mix 1 1).SlopeLe x b) :
    (E.free A).h.SlopeLe x b := by
  let := h.sound.cone
  have := (DegreePair.slopeLe_of_mix zero_lt_one zero_lt_one
    ((h.sound.free.reserve A).ray zero_lt_one zero_lt_one) hs).1
  simpa [Real.sqrt_sq hs.nonneg] using this

lemma loaded_slope {x} {b}
    (hs : ((E.free A).mix 1 1).SlopeLe x b) :
    ((E.obj L.pad.plan).mix 1 1).SlopeLe x (b + 2 * |S.slope C|) := by
  refine ⟨hs.mem, add_nonneg hs.nonneg (by positivity), fun y hy => ?_⟩
  have hf := hs.le (y := y) hy
  rw [DegreePair.mix_one_one, DegreePair.mix_one_one] at hf ⊢

  have v₁ := h.val false
  have v₂ := h.val true
  simp only [DegreePair.side] at v₁ v₂
  rw [v₁, v₁, v₂, v₂]
  linear_combination hf + (abs_le.mp (h.entry.lip false x y)).1 +
    (abs_le.mp (h.entry.lip true x y)).1 +
    2 * (mul_le_mul_of_nonneg_right (le_abs_self (S.slope C)) (dist_nonneg (x := x) (y := y)))

end Valid
end Lamp
end OAI.NumberTheory.Langlands.GaloisReciprocity.Vent
