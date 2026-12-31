module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Powers
public import OAI.NumberTheory.Langlands.Harmonic.NaturalKernel
public import OAI.NumberTheory.Langlands.Harmonic.Presentation
public import OAI.NumberTheory.Langlands.Harmonic.Sigma

/-!
# Transverse kernel pullback from Powers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album

open CategoryTheory FundamentalCurve Sites Forms Lift CompactlySupported

variable {k : Type} [Field k] [Points k] {G : Ground} {H : Harmonic G.K}
  (A : Album k G H)
  {P Q : Permission G.Z} (d₀ : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ)

namespace Powers

open LinearAlgebra.Langlands

variable {A d₀}

/-- Preservation of the balanced condition. -/
lemma weight_pull (p : A.Powers d₀) (f : P ⟶ Q) {t h}
    (e : wtT H.quat t = wtP H d₀ Q h) :
    wtT H.quat (H.pullTens f.sub t) = wtP H d₀ P (G.divPull f h) :=
  ((p.sound P).domain _ _).mp
    ((A.transport f).domain (((p.sound Q).domain _ _).mpr e))

lemma weight_pullC (p : A.Powers d₀) (f : P ⟶ Q) {t} {h : Q.DvsC G.Pt}
    (e : wtTC H.quat t = H.wtPC d₀ h) :
    wtTC H.quat (H.pullTensC f.sub t) =
      H.wtPC (P := P) d₀ (Complexif.map (G.divPull f) h) :=
  let ⟨h₁,h₂⟩ := (H.wt_match d₀ t h).mp e
  (H.wt_match ..).mpr ⟨p.weight_pull f h₁,p.weight_pull f h₂⟩

theorem natural (p : A.Powers d₀) (pres : H.Presented)
    (d : C_c(G.Pt, ℂ) →ₗ[ℂ] ℂ) (hd : ∀ f, d (ccOfReal f) = d₀ f) :
    H.NaturalKernel G d where
  kernelPull {P Q} f := by
    intro h x hk
    let N : Harmonic.Cutoff := ⟨2,le_rfl⟩
    obtain ⟨T,ht,-⟩ := pres N Q.n
    have hx : (H.B N Q.n).gr.Homog 2 (T.sectionL x) := ht.pres hk.homog
    have e : wtTC H.quat (H.sigmaB N _ (T.sectionL x)) = H.wtPC d₀ h := by
      rw [H.wt_sigmaB hx,T.split]
      exact (H.kernel_iff_weight _ _ hd hk.homog h).mp hk
    apply (H.kernel_iff_weight _ _ hd ((H.pullR f.sub).homog hk.homog) _).mpr
    rw [← T.split x,← H.toR_pull le_rfl,← H.wt_sigmaB ((H.pullB ..).homog hx),
      H.sigmaB_pull _ _ (H.pullLegs f.sub) (H.pullLegs_single _) (H.pullLegs_J _) hx]
    exact p.weight_pullC f e

end Powers
end OAI.NumberTheory.Langlands.HeckeLFunctions.Album
