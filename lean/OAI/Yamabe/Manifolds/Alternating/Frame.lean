module

public import OAI.Yamabe.Manifolds.Alternating.Forms

namespace OAI

public section

noncomputable section

namespace Yamabe.Manifolds.Alternating

variable {E F G U V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {m n : ℕ}

@[expose] def frame (g : E ≃L[ℝ] F) (h : U ≃L[ℝ] V) :
    Alternating E U n ≃L[ℝ] Alternating F V n :=
  ContinuousLinearEquiv.equivOfInverse
    (mapL h ∘L pullL g.symm)
    (mapL h.symm ∘L pullL g)
    (by
      intro a; ext v
      change h.symm (h (a (fun i => g.symm (g (v i))))) = _
      simp)
    (by
      intro a; ext v
      change h (h.symm (a (fun i => g (g.symm (v i))))) = _
      simp)

lemma frame_def (g : E ≃L[ℝ] F) (h : U ≃L[ℝ] V) (a : Alternating E U n) :
    frame g h a = map h (pull g.symm a) := rfl

lemma coe_frame (g : E ≃L[ℝ] F) (h : U ≃L[ℝ] V) :
    ((frame g h : Alternating E U n ≃L[ℝ] Alternating F V n) : Alternating E U n →L[ℝ] _) =
      mapL h.toContinuousLinearMap ∘L pullL g.symm.toContinuousLinearMap := rfl

@[simp] lemma frame_apply (g : E ≃L[ℝ] F) (h : U ≃L[ℝ] V) (a : Alternating E U n)
    (v : Fin n → F) : frame g h a v = h (a (fun i => g.symm (v i))) := rfl

@[simp] lemma symm_frame (g : E ≃L[ℝ] F) (h : U ≃L[ℝ] V) :
    (frame (n := n) g h).symm = frame g.symm h.symm := rfl

@[simp] lemma frame_refl :
    frame (n := n) (ContinuousLinearEquiv.refl ℝ E) (ContinuousLinearEquiv.refl ℝ V) =
      ContinuousLinearEquiv.refl _ _ := rfl

@[simp] lemma frame_one : frame (n := n) (1 : E ≃L[ℝ] E) (1 : V ≃L[ℝ] V) = 1 := rfl

lemma frame_trans (g : E ≃L[ℝ] F) (h : U ≃L[ℝ] V)
    (i : F ≃L[ℝ] G) (j : V ≃L[ℝ] W) :
    frame (n := n) (g.trans i) (h.trans j) = (frame g h).trans (frame i j) := rfl

lemma frame_mul (g i : E ≃L[ℝ] E) (h j : V ≃L[ℝ] V) :
    frame (n := n) (g*i) (h*j) = frame g h * frame i j := rfl

lemma frame_inv (g : E ≃L[ℝ] E) (h : V ≃L[ℝ] V) :
    frame (n := n) g⁻¹ h⁻¹ = (frame g h)⁻¹ := rfl

end Yamabe.Manifolds.Alternating

end

end

end OAI
