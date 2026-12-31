module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Size
public import OAI.NumberTheory.Langlands.LatticeModifications.Ring

/-!
# Truncated matrix prescriptions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Shape _root_.OAI.NumberTheory.Langlands.Witt

namespace Osc

variable {G : Ground} {F : FieldOver G}

abbrev MerJet (Q : Osc F) (m : ℕ∞) := JetRing G.p m Q.B

def toMerJet (Q : Osc F) (m : ℕ∞) : Q.WB →+* Q.MerJet m :=
  JetRing.of.comp Witt.WB.witt

variable {Q Q' : Osc F}

def Hom.merJet (f : Hom Q Q') (m : ℕ∞) : Q.MerJet m →+* Q'.MerJet m :=
  JetRing.map f.app.toRingHom

lemma Hom.merJet_toMerJet (f : Hom Q Q') (m) (a) :
    f.merJet m (Q.toMerJet m a) = Q'.toMerJet m (f.wb a) := by
  simp [merJet, toMerJet, Hom.wb]

/-- All available digits satisfy the depth bound. -/
def JetDeep (Q : Osc F) {m} (x : Q.MerJet m) (δ : ℝ) : Prop :=
  ∀ i hi, ‖x.coeff i hi‖ ≤ Real.exp (-δ * G.p^i)

end Osc

section

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}

namespace Shape.Matrices

def merJet (m) (x : S.Matrices Q.WB) : S.Matrices (Q.MerJet m) :=
  map (Q.toMerJet m) x

structure JetAgrees (Q : Osc F) {m} (x y : S.Matrices (Q.MerJet m)) (δ : ℝ) : Prop where
  before (i j e k l) :
    Q.JetDeep (Gauge.matrix ((x i).before j) e k l - Gauge.matrix ((y i).before j) e k l) δ
  last (i e k l) :
    Q.JetDeep (Gauge.matrix (x i).last e k l - Gauge.matrix (y i).last e k l) δ

lemma merJet_map {Q' : Osc F} (f : Osc.Hom Q Q') (m) (x : S.Matrices Q.WB) :
    merJet m (map f.wb x) = map (f.merJet m) (merJet m x) := by
  rw [merJet, merJet, ← map_comp, ← map_comp]
  congr 2
  exact (RingHom.ext (f.merJet_toMerJet _)).symm

end Shape.Matrices

def Scene.MerTune.jet (m) (u : C.MerTune Q) := u.data.merJet m

end

/-- Lift prescribed truncated matrices near a bounded reference.
Can require that the lift agree with a given untruncated lift on
restriction to a point. Loss `2*r` allows for matrix inversion. -/
class JetLiftAPI : Prop where
  lift {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {Q : Osc F} {m : ℕ∞}
      {r δ : ℝ} (hr : 0 ≤ r) (hδ : r < δ)
      {x : S.Matrices Q.WB} (hx : x.Pole r)
      {j : S.Matrices (Q.MerJet m)} (hj : Matrices.JetAgrees Q j (x.merJet m) δ)
      (f : Osc.Hom Q F.osc)
      {v : S.Matrices F.osc.WB} (hv : (Matrices.map f.wb x).Agrees v δ)
      (he : Matrices.map (f.merJet m) j = v.merJet m) :
      ∃ y : S.Matrices Q.WB, x.Agrees y (δ - 2*r) ∧ y.merJet m = j ∧ Matrices.map f.wb y = v

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
