module

public import OAI.NumberTheory.Langlands.MeterScore
public import OAI.NumberTheory.Langlands.Meter.Joint
public import OAI.NumberTheory.Langlands.MeterTensor
public import OAI.NumberTheory.Langlands.IndepPair.ScoreTensor
public import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Scores vs meters: laws; representation of opposite scores as meters
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Meter

open Filter MeasureTheory Set

variable {α : Type*} [CompleteLattice α] [Ranked α] [CutOK α]

theorem exists_score {F H : Score α} (h : F + H = 0) :
    ∃ m : Meter α ℝ, m.score = F ∧ m.negScore = H := by
  obtain ⟨m,h₁,h₂,-⟩ := (F.realizes_fst H).exists_meter (F.realizes_snd H) h
  exact ⟨m,h₁,h₂⟩

@[simp] theorem law_score (m : Meter α ℝ) : m.score.law = m.measure :=
  (m.read_self.realizes.law).trans (Measure.map_id (μ := m.measure))

@[simp] theorem law_negScore (m : Meter α ℝ) : m.negScore.law = m.measure.map (-·) := by
  rw [negScore, law_score, measure_map]

theorem Joint.pairLaw {m n : Meter α ℝ} (h : m.Joint n) :
    m.score.pairLaw n.score = (m.prod n).measure :=
  (h.left.realizes.pairLaw h.right.realizes).trans (Measure.map_id (μ := (m.prod n).measure))

namespace Read

variable {Ω : Type*} [MeasurableSpace Ω]
  {m n : Meter α ℝ} {p : Meter α Ω} {f g : Ω → ℝ}
  (h : p.Read m f)
include h

theorem score_law : m.score.law = p.measure.map f := h.realizes.law
theorem score_mean : m.score.mean = ∫ x, f x ∂p.measure := h.realizes.mean
theorem score_l2 : m.score.L2 ↔ Integrable (fun x ↦ f x ^ 2) p.measure := h.realizes.l2_iff
theorem negScore_mean : m.negScore.mean = ∫ x, -f x ∂p.measure := h.realizes_neg.mean

variable (k : p.Read n g)
include k

theorem score_pairLaw :
    m.score.pairLaw n.score = p.measure.map (fun x ↦ (f x,g x)) :=
  h.realizes.pairLaw k.realizes

theorem score_pair : m.score.pair n.score = ∫ x, f x * g x ∂p.measure :=
  h.realizes.pair k.realizes

theorem score_d2 : m.score.d2 n.score = Real.sqrt (∫ x, (f x - g x)^2 ∂p.measure) :=
  h.realizes.d2 k.realizes

end Read

theorem mean_negScore (m : Meter α ℝ) : m.negScore.mean = -m.score.mean := by
  rw [m.read_self.negScore_mean, m.read_self.score_mean, integral_neg]

theorem L2_negScore (m : Meter α ℝ) : m.negScore.L2 ↔ m.score.L2 := by
  rw [negScore, (m.read_map _ _).score_l2, m.read_self.score_l2]
  simp


end OAI.NumberTheory.Langlands.Meter

namespace OAI.NumberTheory.Langlands.Grid.ReadMeter

open Filter MeasureTheory Set

variable {α : Type*} [CompleteLattice α] [Ranked α] [CutOK α]
  {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω]
  {G : Grid Ω α}
  {ι : Type*} {S : ι → Type*} [∀ i, MeasurableSpace (S i)]

theorem pi_iff {p : Meter α (∀ i, S i)} {f} :
    G.ReadMeter p f ↔ ∀ i, G.ReadMeter (p.marginal i) (fun x ↦ f x i) := by
  refine ⟨fun h i ↦ h.trans (p.read_marginal _), fun h ↦ ?_⟩
  obtain ⟨q,hq⟩ := exists_readMeter_of_generateFrom (G := G)
    (Measurable.of_eval (f := f) fun i ↦ (h i).meas) Meter.generateFrom_pi_coords (by
      rintro _ ⟨i,s,hs,rfl⟩
      exact ⟨(h i).upper _ hs,(h i).upper _ hs.compl⟩)
  have he : q = p := Meter.ext_pi (fun i ↦ (hq.trans (q.read_marginal i)).unique (h i))
  exact he ▸ hq

theorem pi [∀ i, StandardBorelSpace (S i)] {m : ∀ i, Meter α (S i)} {f : ∀ i, Ω → S i}
    (h : ∀ i, G.ReadMeter (m i) (f i)) :
    G.ReadMeter (Meter.pi m (fun i j ↦ (h i).commute (h j))) (fun x i ↦ f i x) := by
  simpa only [pi_iff,Meter.marginal_pi]

end OAI.NumberTheory.Langlands.Grid.ReadMeter

namespace OAI.NumberTheory.Langlands.Meter

open Filter MeasureTheory Set

variable {α : Type*} [CompleteLattice α] [Ranked α] [CutOK α]
  {β : Type*} [CompleteLattice β] [Ranked β] [CutOK β]
  {γ : Type*} [CompleteLattice γ] [Ranked γ] [CutOK γ]

@[simp] theorem score_push (m : Meter α ℝ) (F : RankHom α β) :
    (m.push F).score = F.mapScore m.score := by
  ext
  simp

@[simp] theorem negScore_push (m : Meter α ℝ) (F : RankHom α β) :
    (m.push F).negScore = F.mapScore m.negScore := by
  ext
  simp

@[simp] theorem score_const (a : ℝ) : (const α a).score = Score.constant a := by
  ext t
  simp [cell_const _ _ measurableSet_Ici]

@[simp] theorem negScore_const (a : ℝ) : (const α a).negScore = Score.constant (-a) := by
  simp [negScore]

variable (p : Meter α (ℝ × ℝ))

theorem score_map_add :
    (p.map _ measurable_add).score = p.fst.score + p.snd.score :=
  ((p.read_map _ _).realizes.eq_iff
    (p.read_fst.realizes.add p.read_snd.realizes)).mpr .rfl

theorem negScore_map_add :
    (p.map _ measurable_add).negScore = p.fst.negScore + p.snd.negScore :=
  ((p.read_map _ _).realizes_neg.eq_iff
    (p.read_fst.realizes_neg.add p.read_snd.realizes_neg)).mpr
      (.of_forall fun _ ↦ neg_add ..)

variable (m : Meter α ℝ)

theorem score_map_scale {a : ℝ} (ha : 0 ≤ a) :
    (m.map (a * ·) (measurable_const.mul measurable_id)).score = m.score.scale a :=
  ((m.read_map _ _).realizes.eq_iff (m.read_self.realizes.scale ha)).mpr .rfl

theorem negScore_map_scale {a : ℝ} (ha : 0 ≤ a) :
    (m.map (a * ·) (measurable_const.mul measurable_id)).negScore = m.negScore.scale a :=
  ((m.read_map _ _).realizes_neg.eq_iff (m.read_self.realizes_neg.scale ha)).mpr
    (.of_forall fun _ ↦ (mul_neg ..).symm)

variable (n : Meter β ℝ) (P : IndepPair α β γ)

theorem score_tensor_add :
    ((m.tensor n P).map _ measurable_add).score = P.tensor m.score n.score := by
  have h := (m.commute_onLeft_onRight n P).joint
  rw [score_map_add, tensor, h.fst_prod, h.snd_prod, IndepPair.tensor,
    ← score_push, ← score_push]
  rfl

theorem negScore_tensor_add :
    ((m.tensor n P).map _ measurable_add).negScore = P.tensor m.negScore n.negScore := by
  have h := (m.commute_onLeft_onRight n P).joint
  rw [negScore_map_add, tensor, h.fst_prod, h.snd_prod, IndepPair.tensor,
    ← negScore_push, ← negScore_push]
  rfl

end OAI.NumberTheory.Langlands.Meter
