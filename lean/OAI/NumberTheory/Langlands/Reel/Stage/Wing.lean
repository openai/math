module

public import OAI.NumberTheory.Langlands.Reel.Thinning
public import OAI.NumberTheory.Langlands.Reel.Stage.Recovery
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Wings to axis readings -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel.Stage

open ArithmeticGeometry.Langlands
open _root_.Matrix _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] {C : Reel K}
    {D : Hub} {n m : ℕ}

/-- Full-mask stage realization and precision tracking. -/
structure Perch (b : Stage (integers D.K) (AbsGal ℚ) n m) (u : AbsGal ℚ) (l : ℕ)
    (τ : C.Tint D n) (Y : C.Hidden D n m) : Prop extends b.Centered u where
  firm : Firm l (1 - b.V u)
  V (k g) : τ.V k ((C.F k).proj g) = (b.V g).map (Word.mk k)
  O (k g) : Y.O k ((C.F k).proj g) = (b.O g).map (Word.mk k)
  same (k g g') : (C.F k).proj g = (C.F k).proj g' → b.Same (l+k) g g'

variable {k : ℕ}

def flapH (x : Wing D n m k) : Read D n m k :=
  Matrix.fromCols 1 (Matrix.fromCols 0 (-x))

def flapV (x : Wing D n m k) : Read D n m k :=
  Matrix.fromCols 0 (Matrix.fromCols 1 x)


lemma reduce_flapH (le : 1 ≤ k) (x : Wing D n m k) :
    (flapH x).map (Word.reduce le) = flapH (x.map (Word.reduce le)) := by
  ext i (j|j|j) <;> simp [flapH,Matrix.one_apply]

lemma reduce_flapV (le : 1 ≤ k) (x : Wing D n m k) :
    (flapV x).map (Word.reduce le) = flapV (x.map (Word.reduce le)) := by
  ext i (j|j|j) <;> simp [flapV,Matrix.one_apply]

def flaps (w : C.A k → Wing D n m k) : C.Pair D n m k :=
  ⟨fun x => flapH (w x),fun x => flapV (w x)⟩

lemma flaps_pivot (w : C.A k → Wing D n m k) : (flaps w).Pivot :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

variable {b : Stage (integers D.K) (AbsGal ℚ) n m} {u : AbsGal ℚ} {l : ℕ}
    {τ : C.Tint D n} {Y : C.Hidden D n m}

lemma Centered.hears (h : b.Centered u) {P : Read D n m 1 → Prop}
    (hh : ∀ g, P (flapH ((b.C g).map (Word.mk 1))))
    (hv : ∀ g, P (flapV ((b.C g).map (Word.mk 1)))) :
    Hidden.Span P := by
  intro x hx
  have a := hx _ (hh u)
  have v := hx _ (hv u)
  simp [flapH,flapV,h.center,fromCols_mulVec] at a v
  have z : (x ∘ Sum.inr) ∘ Sum.inr = 0 := by
    refine h.detect.span (Word.mk 1) _ (fun g => ?_)
    simpa [flapV,fromCols_mulVec,v] using hx _ (hv g)
  funext j
  rcases j with j|j|j
  · exact congrFun a j
  · exact congrFun v j
  · exact congrFun z j

namespace Perch

variable (h : b.Perch u l τ Y)
include h

lemma output (k g) :
    Y.O k ((C.F k).proj g) =
      fromCols ((b.V g).map (Word.mk k)) (fromCols 1 ((b.C g).map (Word.mk k))) := by
  rw [h.O,← h.hor,← Matrix.map_one (Word.mk _) (map_zero _) (map_one _),← h.ver g]
  ext i (j|j|j) <;> rfl

lemma pivot : Y.Pivot τ := by
  constructor
  · intro k g
    obtain ⟨g,rfl⟩ := (C.F k).surjective_proj g
    rw [h.output,h.V]
    rfl
  · intro k g
    obtain ⟨g,rfl⟩ := (C.F k).surjective_proj g
    rw [h.output]
    rfl

lemma C_eq (k g g') (e : (C.F k).proj g = (C.F k).proj g') :
    (b.C g).map (Word.mk k) = (b.C g').map (Word.mk k) :=
  congrArg (fun x => x.submatrix id (Sum.inr ∘ Sum.inr))
    ((h.O k g).symm.trans (by rw [e,h.O]))

variable {p : Nat.Primes} {w : C.A k → Wing D n m k}

lemma splits (wing : b.Winging (C.F k).proj (C.initial k p) w) :
    Y.Splits τ p 1 (flaps w) := by
  intro x e g _
  obtain ⟨g,rfl⟩ := (C.F k).surjective_proj g
  simp only [flaps,flapH,flapV,one_smul,h.output,h.V,mul_fromCols,
    wing _ e,Matrix.mul_one,Matrix.mul_zero,Matrix.mul_neg]
  ext i (j|j|j) <;> simp

lemma recovers (t : AbsGal ℚ)
    (d : ∀ le : 1 ≤ k, ∀ g : AbsGal ℚ,
      (w ((C.F k).proj g * C.initial k p * ((C.F k).proj g)⁻¹)).map (Word.reduce le) =
        (b.C (g*t)).map (Word.mk 1)) :
    (flaps w).Recovers (chance C) p := by
  intro le
  have both (g : AbsGal ℚ) v s
      (e : (C.F 1).proj s = (C.F 1).proj (g/t))
      (r : (C.F k).proj s = C.label k v) :
      (w (C.geom k p v)).map (Word.reduce le) = (b.C g).map (Word.mk 1) := by
    rw [C.geom_formula,← r,d]
    exact h.C_eq _ _ _ (by simp [e])
  apply h.toCentered.hears
  · intro g; left; apply chance_le ((C.F 1).proj (g/t))
    intro v s e r
    simp only [flaps,reduce_flapH,both g v s e r]
  · intro g; right; apply chance_le ((C.F 1).proj (g/t))
    intro v s e r
    simp only [flaps,reduce_flapV,both g v s e r]

lemma perch_pair (f : AbsGal ℚ)
    (near : (C.F 1).proj f = (C.F 1).proj u)
    (conj : IsConj (C.initial k p) ((C.F k).proj f)) :
    (∃ R : C.Pair D n m k, Y.Splits τ p 1 R ∧ R.Pivot ∧ R.Recovers (chance C) p) ∧
    (∃ w : C.A k → Wing D n m k, b.Winging (C.F k).proj (C.initial k p) w) := by
  obtain ⟨X,s⟩ := h.toCentered.spin h.firm (h.same _ _ _ near)
  obtain ⟨w,hw⟩ := s.wing h.toCentered (C.F k).proj (h.same k)
  have wing := h.toCentered.winging (C.F k).surjective_proj conj hw
  refine ⟨⟨_,h.splits wing,flaps_pivot _,?_⟩,w,wing⟩
  obtain ⟨x,e⟩ := isConj_iff.mp conj.symm
  obtain ⟨t,rfl⟩ := (C.F k).surjective_proj x
  apply h.recovers t
  intro le g
  rw [show (C.F k).proj g * C.initial k p * _ =
      (C.F k).proj (g*t) * (C.F k).proj f * ((C.F k).proj (g*t))⁻¹ by rw [← e,map_mul]; group,
    hw,down,s.digit]

end Perch
end OAI.NumberTheory.Langlands.Reel.Stage
