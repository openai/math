module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.CrossNear
public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeFil
public import OAI.NumberTheory.Langlands.Witt.Frame.FrameFil

/-!
# Tube comparison interface
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.OAI.NumberTheory.Langlands.Witt Scene Shape

section

variable {G : Ground} (F : FieldOver G)

abbrev FieldOver.mixFil (δ : ℝ) (a : ℤ) :=
  Frame.fil G.p F.K (δ / Real.log G.p) a

abbrev FieldOver.level (n : ℕ) : Ideal F.W :=
  Ideal.span {(G.p : F.W)^n}

abbrev FieldOver.mixed (δ : ℝ) (n : ℕ) : Ideal F.W :=
  F.osc.bracket δ ⊔ F.level n

end

namespace Scene.Tune

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C C' : Scene S F}

/-- Ambient denominator bound at a fixed depth. -/
structure Denom (x : C.Tune F.osc) (δ : ℝ) (b : ℤ) : Prop where
  tag (j) : ((C.tag j).z⁻¹).val ∈ F.mixFil δ (-b)
  close (i e j k) : Gauge.matrix (x.close i) e j k ∈ F.mixFil δ (-b)
  inv (i e j k) : Gauge.matrix ((x.close i)⁻¹) e j k ∈ F.mixFil δ (-b)

/-- Congruence of data modulo the ideal `I`. -/
structure DataMod (x : C.Tune F.osc) (y : C'.Tune F.osc) (I : Ideal F.W) : Prop where
  before (i j) : Gauge.Congr I ((x i).data.before j) ((y i).data.before j)
  last (i) : Gauge.Congr I (x i).data.last (y i).data.last

/-- Reduced closing frames agree to order `m`. -/
def RedNear (x : C.Tune F.osc) (y : C'.Tune F.osc) (m : ℤ) :=
  ∀ i, (MatFamily.map (Frame.red R.p F.K)
    (Gauge.matrix (x.close i) - Gauge.matrix (y.close i))).Fil m

/-- Same strings, by changes of frame reducing to identity at `m`. -/
structure HighShift (x y : C.Tune F.osc) (m : ℕ) : Prop where
  strings : y.toFramed.strings = x.toFramed.strings
  data : y.DataMod x (F.level m)
  actor (i) : ∃ a : (S.profile i).Actors (C.tags i).tag,
    (y i).data = a.act (C.tags i).FA (x i).data ∧
    y.close i * Gauge.map (algebraMap F.W F.Frame) a.close = x.close i ∧
    Gauge.Congr (F.level m) a.close 1 ∧
    ∀ j, Gauge.Congr (F.level m) (Step.Edge.src (a.edge j)) 1 ∧
      Gauge.Congr (F.level m) (Step.Edge.dst (a.edge j)) 1

end Scene.Tune

class TubeAPI : Prop where
  compare {R : Roster} (S : Shape R) (b : ℤ) (m : ℕ) :
      ∃ n, ∀ {F : FieldOver R.toGround} {C C' : Scene S F} {δ}
        {x : C.Tune F.osc} {y : C'.Tune F.osc},
        0 < δ → C.TagsNear C' δ → x.Denom δ b →
        y.DataMod x (F.mixed δ n) → y.RedNear x n →
        ∃ y', y.HighShift y' m ∧ y'.mer.Agrees x.mer δ ∧
          CrossNear (.const δ) y.toFramed.strings x.toFramed.strings
  relay {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C C' : Scene S F}
      (x : C.Tune F.osc) {z : C'.Strings} {δ} (hδ : 0 < δ) (ht : C.TagsNear C' δ)
      (hz : CrossNear (.const δ) x.toFramed.strings z) :
      ∃ y : C'.Tune F.osc, y.toFramed.strings = z ∧ y.mer.Agrees x.mer δ
  extend {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
      (x : C.Tune F.osc) (D r : ℝ) (hr : 0 < r) :
      ∃ b, ∀ {C' : Scene S F} (y : C'.Tune F.osc) {δ}, 0 < δ → δ ≤ D →
        C.TagsNear C' δ →
        (∀ i, Coset.Close (F.depth (r * δ))
          ((x i).string.lat (Fin.last _)) ((y i).string.lat (Fin.last _))) →
        y.Denom δ b

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
