module

public import OAI.NumberTheory.Langlands.Harmonic.Total
public import OAI.NumberTheory.Langlands.Harmonic.Weights

/-!
# The map sigma on the completed exterior square
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open Analysis.Langlands LinearAlgebra.Langlands

open HeckeLFunctions
open Arena PTensor FundamentalCurve.Context CategoryTheory

variable {K : Type} [Group K] [TopologicalSpace K]
  (H : Harmonic K)
  {n m : ℕ}
  {M N : Cutoff}

/-- The two-step algebra on all forms with sigma as alternating product. -/
def sigmaTarget (n) : Quad (Legs n H) (Complexif (Tens n H)) where
  μ := (legQuat H.quat n).sigma
  skew := (legQuat H.quat n).sigma_swap
  height := 2
  pos := by decide
  vanish h := (lt_irrefl _ h).elim

variable (N)

/-- The map into the two-step algebra. -/
def readB (n) : (H.B N n).Hom (H.sigmaTarget n).arena :=
  (Exterior.lift (Exterior.eligible_of_height N
    (H.sigmaTarget n).form (H.sigmaTarget n).homog_form N.prop)).comp (H.toTotal N n)

lemma readB_forms (v) :
    H.readB N n (H.formsB N n v) = (H.sigmaTarget n).form v := by
  rw [readB,SHom.comp_apply,toTotal_forms,Exterior.lift_form]

lemma readB_form (i : Fin n) (v) :
    H.readB N n (H.formB N i v) = (H.sigmaTarget n).form (Legs.single ℂ i v) := by
  rw [← formsB_single, readB_forms]

/-- Sigma map. -/
def sigmaB (n) : H.B N n →L[ℂ] Complexif (Tens n H) :=
  (H.sigmaTarget n).top.comp (H.readB N n).L

lemma sigmaB_pair (u v) :
    H.sigmaB N n (H.formsB N n u * H.formsB N n v) =
      (legQuat H.quat n).sigma u v := by
  rw [sigmaB,ContinuousLinearMap.comp_apply,SHom.L_coe,map_mul,
      readB_forms,readB_forms,Quad.form_mul_form,Quad.top_last]
  rfl

lemma sigmaB_single (i j : Fin n) (u v) :
    H.sigmaB N n (H.formB N i u * H.formB N j v) =
      (legQuat H.quat n).sigma (Legs.single ℂ i u) (Legs.single ℂ j v) := by
  rw [← formsB_single, ← formsB_single,sigmaB_pair]

variable {N}

lemma wt_sigmaB {x} (hx : (H.B N n).gr.Homog 2 x) :
    wtTC H.quat (H.sigmaB N n x) = H.wtR n (H.toR N n x) := by
  refine (H.B_generates N).eq_pair ((wtTC H.quat).comp (H.sigmaB N n))
    ((H.wtR n).comp (H.toR N n).L) ?_ hx
  rintro ⟨i,u⟩ ⟨j,v⟩
  simp only [ContinuousLinearMap.comp_apply, SHom.L_coe]
  rw [sigmaB_single,wt_sigma,map_mul (H.toR N n),toR_form,toR_form]

lemma sigmaB_pull (h : M ≤ N) (s : free (TimeGroup K) m ⟶ free (TimeGroup K) n)
    (u : Legs n H →L[ℂ] Legs m H)
    (hs : ∀ i v, u (Legs.single ℂ i v) =
      Legs.single ℂ (s.label i).leg (H.pull (s.label i).z v))
    (hu : ∀ v, u ((legQuat H.quat n).J v) = (legQuat H.quat m).J (u v))
    {x} (hx : (H.B N n).gr.Homog 2 x) :
    H.sigmaB M m (H.pullB h s x) =
      Complexif.mapL (PSquare.map (u.restrictScalars ℝ)) (H.sigmaB N n x) := by
  refine (H.B_generates N).eq_pair ((H.sigmaB M m).comp (H.pullB h s).L)
    ((Complexif.mapL (PSquare.map (u.restrictScalars ℝ))).comp (H.sigmaB N n)) ?_ hx
  rintro ⟨i,v⟩ ⟨j,w⟩
  simp only [ContinuousLinearMap.comp_apply, SHom.L_coe]
  rw [map_mul,pullB_form,pullB_form,sigmaB_single,sigmaB_single,
    ← hs, ← hs]
  exact QuatStr.sigma_map _ _ u hu _ _

lemma sigmaB_j {x} (hx : (H.B N n).gr.Homog 2 x) :
    H.sigmaB N n (H.jB N n x) = Complexif.conj (H.sigmaB N n x) := by
  refine (H.B_generates N).of_pair hx (fun x =>
    H.sigmaB N n (H.jB N n x) = Complexif.conj (H.sigmaB N n x))
    ?_ (by simp) ?_ ?_ ?_
  · refine isClosed_eq ((H.sigmaB N n).continuous.comp (map_continuous _))
      (Complexif.continuous_of ?_ ?_)
    · simp only [Complexif.conj_re]
      exact Complexif.continuous_re.comp (H.sigmaB N n).continuous
    · simp only [Complexif.conj_im]
      exact (Complexif.continuous_im.comp (H.sigmaB N n).continuous).neg
  · have he (i : Fin n) (v : H) :
        Legs.single ℂ i (H.quat.J v) = (legQuat H.quat n).J (Legs.single ℂ i v) := by
      ext j; by_cases h : j = i <;> simp [Legs.single_apply,legQuat_J,h]
    rintro ⟨i,v⟩ ⟨j,w⟩
    dsimp only
    rw [map_mul,jB_form,jB_form,sigmaB_single,sigmaB_single,he,he,QuatStr.sigma_J]
  · intro c x hx; rw [map_smulₛₗ,map_smul,map_smul,map_smulₛₗ,hx]
  · intro x y hx hy; rw [map_add,map_add,hx,hy,map_add,map_add]

end OAI.NumberTheory.Langlands.Harmonic
