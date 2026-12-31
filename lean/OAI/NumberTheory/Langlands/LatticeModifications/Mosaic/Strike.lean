module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Aiming
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed

/-! # Striking a mosaic template -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

variable {n : ℕ} {E : Type} {P : Profile n E} (a : Mosaic P.word)
  (l : a.Levels) {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

/-- Aim of preceding edge. -/
def after (g : a.Bases A) : P.Vertex → Gauge n E A := Fin.cases 1 (a.aim l g)

/-- Vertex matrices of the template. -/
def sheet (g : a.Bases A) : P.VertexData A :=
  (fun
    | .inl i => (a.after l g i.castSucc)⁻¹ * a.aim l g i
    | .inr _ => 1, (a.after l g (Fin.last _))⁻¹)

lemma after_map (g : a.Bases A) (v : P.Vertex) (f : A →+* B) :
    Gauge.map f (a.after l g v) = a.after l (a.sendBases f g) v := by
  cases v using Fin.cases with
  | zero => exact map_one _
  | succ i => exact a.aim_map ..

lemma sheet_map (g : a.Bases A) (f : A →+* B) :
    Profile.VertexData.map f (a.sheet l g) = a.sheet l (a.sendBases f g) := by
  apply Prod.ext
  · funext i
    cases i with
    | inl i =>
      change Gauge.map f ((_ : Gauge n E A)⁻¹ * _) = _
      rw [map_mul, map_inv, after_map, aim_map]
      rfl
    | inr i => exact map_one _
  · change Gauge.map f ((_ : Gauge n E A)⁻¹) = _
    rw [map_inv,after_map]
    rfl

variable [Algebra A R] (D : Tags P A R) (z : Rˣ)
  (h : ∀ i, D.z (.inl i) = z)
  (g : a.Bases A)
include h

lemma exists_strike :
    ∃ x : D.Framed, x.data = a.sheet l g ∧ x.close = 1 ∧
      x.latFrame = fun v => a.face l (a.sendBases (algebraMap A R) g) z v *
        Gauge.map (algebraMap A R) (a.after l g v) := by
  apply Tags.Framed.exists_framed
  · simp [face_zero,after]
  · intro i
    rw [h]
    change _ = _ * Gauge.map (algebraMap A R)
      ((a.after l g i.castSucc)⁻¹ * a.aim l g i) * (P.word.get i).diag z
    rw [map_mul,map_inv, ← mul_assoc, mul_inv_cancel_right, aim_map, face_step]
    exact congrArg (_ * ·) (a.aim_map ..)
  · change _ = _ * Gauge.map (algebraMap A R) ((a.after l g (Fin.last _))⁻¹)
    rw [face_last,one_mul,map_inv,mul_inv_cancel]

def strike : D.Framed := ⟨a.sheet l g,1, by
  obtain ⟨x,h₁,h₂,-⟩ := a.exists_strike l D z h g
  simpa only [h₁,h₂] using x.lang⟩

lemma strike_data : (a.strike l D z h g).data = a.sheet l g := rfl

lemma strike_close : (a.strike l D z h g).close = 1 := rfl

lemma strike_latFrame (v : P.Vertex) :
    (a.strike l D z h g).latFrame v = a.face l (a.sendBases (algebraMap A R) g) z v *
      Gauge.map (algebraMap A R) (a.after l g v) := by
  obtain ⟨x,h₁,h₂,h₃⟩ := a.exists_strike l D z h g

  rw [← show x = a.strike l D z h g from Tags.Framed.ext h₁ h₂, h₃]

lemma strike_lat (v : P.Vertex) :
    (a.strike l D z h g).string.lat v =
      Coset.mk A (a.face l (a.sendBases (algebraMap A R) g) z v) := by
  rw [Tags.Framed.string_lat, strike_latFrame, Coset.mk_mul_map]

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
