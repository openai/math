module

import OAI.NumberTheory.Langlands.RankHom.RankHomLiftScore
public import OAI.NumberTheory.Langlands.Thermometer
public import OAI.NumberTheory.Langlands.MeterScoreGrid

/-!
# Lifting a thermometer

The range of pushforward of thermometers through a scale-one tensor functor is
described by slotwise lifting of cuts on both sides.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Set

namespace Meter

variable {L M : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]

theorem score_l2_iff (m : Meter L ℝ) : m.score.L2 ↔ Integrable (fun x => x ^ 2) m.measure := by
  rw [Score.L2, law_score]

theorem negScore_l2_iff (m : Meter L ℝ) :
    m.negScore.L2 ↔ Integrable (fun x => x ^ 2) m.measure := by
  rw [Score.L2, law_negScore, integrable_map_measure (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]

def score₂ (m : Meter L ℝ) (h : Integrable (fun x => x ^ 2) m.measure) : Score2 L :=
  ⟨m.score, m.score_l2_iff.mpr h⟩

def negScore₂ (m : Meter L ℝ) (h : Integrable (fun x => x ^ 2) m.measure) : Score2 L :=
  ⟨m.negScore, m.negScore_l2_iff.mpr h⟩

theorem lift_of_ge (m : Meter M ℝ) (f : RankHom L M) (hf : 0 < f.scale)
    (hp : ∀ t, m.score.ge t ∈ range f)
    (hn : ∀ t, m.negScore.ge t ∈ range f) :
    ∃ n : Meter L ℝ, n.push f = m := by
  obtain ⟨F, hF⟩ := (f.exists_mapScore_eq_iff _ hf).mpr hp
  obtain ⟨G, hG⟩ := (f.exists_mapScore_eq_iff _ hf).mpr hn
  have h : F + G = 0 := by
    apply f.mapScore_injective hf
    rw [RankHom.mapScore_add, hF, hG, score_add_negScore, RankHom.mapScore_zero]
  obtain ⟨n, h₁, h₂⟩ := exists_score h
  exact ⟨n, ext_score (by rw [score_push, h₁, hF]) (by rw [negScore_push, h₂, hG])⟩

variable {C : Ac} [Abel C] [Measured C] [Tensor C] [TensorMeasured C]
  [LengthComplete C] {X Y : C}

theorem boxJoint {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [StandardBorelSpace S] [StandardBorelSpace T]
    (m : Meter (Sb X) S) (n : Meter (Sb Y) T) : m.BoxJoint n :=
  (m.commute_onLeft_onRight n _).joint

theorem score_tensorAdd (m : Meter (Sb X) ℝ) (n : Meter (Sb Y) ℝ) :
    (m.tensorAdd n).score = (Sb.pair X Y).tensor m.score n.score := score_tensor_add ..

theorem negScore_tensorAdd (m : Meter (Sb X) ℝ) (n : Meter (Sb Y) ℝ) :
    (m.tensorAdd n).negScore = (Sb.pair X Y).tensor m.negScore n.negScore := negScore_tensor_add ..

end Meter

namespace Thermometer

variable {C : Ac} [Abel C] [Measured C] [Tensor C] [TensorMeasured C]
  {Γ : SG} {F : SGFun Γ C.core}
variable {D : Ac} [Abel D] [Measured D] [Tensor D] [TensorMeasured D]
  (G : TFun C D) (s : G.toAF.Scales 1)

theorem push_injective : Function.Injective (fun T : Thermometer F => T.push G s) := by
  intro T U h
  refine Thermometer.ext (funext fun A => ?_)
  exact Meter.push_injective (f := s.rankHom _) (by simp) (congrArg (m · A) h)

variable [LengthComplete C]

theorem lift_of_meters (T : Thermometer (F.seq G.core))
    (h : ∀ A : Γ, ∃ n, Meter.push n (s.rankHom (F A)) = T.m A) :
    ∃ T₀ : Thermometer F, T₀.push G s = T := by
  choose n hn using h
  have inj (A : Γ) := Meter.push_injective (S := ℝ) (f := s.rankHom (F A)) (by simp)
  let T₀ : Thermometer F := {
    m := n
    integrable A := by
      have hT := T.integrable A
      simpa [← hn, Meter.measure_push] using hT
    natural e := by
      apply inj
      dsimp only
      rw [Meter.push_via, hn, hn]
      exact T.natural e
    one := by
      apply inj
      dsimp only
      rw [hn, Meter.push_const]
      exact T.one
    joint A B := Meter.boxJoint _ _
    mul A B := by
      apply inj
      dsimp only
      rw [hn, Meter.push_via, Meter.push_tensorAdd G s (Meter.boxJoint _ _),
        hn, hn, ← Meter.via_trans]
      exact T.mul A B
  }
  exact ⟨T₀, Thermometer.ext (funext hn)⟩

variable [LengthComplete D]

theorem lift_of_ge (T : Thermometer (F.seq G.core))
    (hp : ∀ A t, (T.m A).score.ge t ∈ range (s.rankHom (F A)))
    (hn : ∀ A t, (T.m A).negScore.ge t ∈ range (s.rankHom (F A))) :
    ∃ T₀ : Thermometer F, T₀.push G s = T :=
  lift_of_meters G s T fun A =>
    Meter.lift_of_ge _ _ (by simp) (hp A) (hn A)

end Thermometer
end OAI.NumberTheory.Langlands

/-! ## Transport of readings -/

namespace OAI.NumberTheory.Langlands.Meter

variable {C : Ac} [Abel C] [Measured C] {X Y : C}
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

theorem Read.via {p : Meter (Sb X) S} {m : Meter (Sb X) T}
    {f} (h : p.Read m f) (e : IsoA X Y) :
    (p.via e).Read (m.via e) f := h.push _

variable [Tensor C] [TensorMeasured C]
variable [LengthComplete C]
variable {p : Meter (Sb X) S} {q : Meter (Sb Y) T}

theorem Read.spaceTensor_of_joint
    {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {m : Meter (Sb X) U} {n : Meter (Sb Y) V}
    {f g} (h : p.Read m f) (k : q.Read n g) (j : p.BoxJoint q) :
    (p.spaceTensor q).Read (m.spaceTensor n) (fun z => (f z.1, g z.2)) :=
  (j.left.trans (h.push (Sb.pair X Y).leftHom)).prod
    (j.right.trans (k.push (Sb.pair X Y).rightHom))

theorem Read.tensorAdd_of_joint {m : Meter (Sb X) ℝ} {n : Meter (Sb Y) ℝ}
    {f g} (h : p.Read m f) (k : q.Read n g) (j : p.BoxJoint q) :
    (p.spaceTensor q).Read (m.tensorAdd n) (fun z => f z.1 + g z.2) :=
  (h.spaceTensor_of_joint k j).map _ measurable_add

end OAI.NumberTheory.Langlands.Meter
