module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.ThetaPositive
public import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange

/-!
# Target: existence of theta normal form
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

/-- Existence of theta frames. -/
class AppellTheory : Prop where
  exists_theta {k : Type} [Field k] {A : AGp (Sp k)} (h : A.AbVar)
    (s : (Sp k).pt ℂ) (L : A.alg.X.Line) :
    Nonempty (A.Theta s L)

export AppellTheory (exists_theta)

variable [ExpTheory] [AppellTheory] {k : Type} [Field k] {A : AGp (Sp k)}

lemma exists_positive (h : A.AbVar) (s : (Sp k).pt ℂ) :
    ∃ (L : A.alg.X.Line) (T : A.Theta s L), T.Positive := by
  have := h.projective
  obtain ⟨P,hP⟩ := IsProjective.exists_isVeryAmple A.alg.π
  obtain ⟨T⟩ := exists_theta h s P⁻¹
  exact ⟨_,T,T.positive h (by simpa)⟩

def AbVar.theta (h : A.AbVar) (s : (Sp k).pt ℂ) (L : A.alg.X.Line) : A.Theta s L :=
  (exists_theta h s L).some

lemma Theta.eq_theta {s : (Sp k).pt ℂ} {L : A.alg.X.Line}
    (T : A.Theta s L) (h : A.AbVar) :
    T = h.theta s L := T.unique _ h

lemma herm_back {k' : Type} [Field k'] {B : AGp (Sp k')}
    {u : Sp k' ⟶ Sp k} (h : A.AbVar) (a : Cart u B A)
    {s : (Sp k).pt ℂ} {t : (Sp k').pt ℂ} (e : u.pt t = s)
    (L : A.alg.X.Line) (v w : B.Lie t) :
    B.herm t (a.alg.hom.lineMap L) v w =
      A.herm s L (a.d e v) (a.d e w) := by
  obtain ⟨T⟩ := exists_theta h s L
  rw [← T.H_eq h, ← (T.back a e).H_eq (h.of_cart a), Theta.back_H]

end OAI.NumberTheory.Transcendence.AGp
