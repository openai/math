module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Slide
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Lift
import OAI.NumberTheory.Transcendence.Groups.RSys.Generated

/-! Tensor operations for pure variations. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.View
open Groups Curves Matrix H.VHS
open scoped Kronecker

variable {r : ℕ} {f : MvPolynomial (Fin r) ℂ} {a : DOpen f} {V : View f a}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : V.Pan n} {Y : V.Pan m} {w u : ℤ} {B : Matrix n n ℂ} {D : Matrix m m ℂ}


lemma continuousEt_closed : RSys.Pred.TensorClosed (@ContinuousEt _ _ _ V) := by
  rw [RSys.Pred.tensorClosed_iff_generate_le]
  intro _ _ _ X h p
  exact RSys.Pred.generate_le (fun _ _ _ _ h => h p)
    (lifts_closed p (@Port.et _ _ _ V p) id Function.surjective_id) _ _ _ X h

lemma ContinuousEt.mul (h : ContinuousEt X) (p : Nat.Primes) (x y : V.Γ) :
    X.T (.et p (x * y)) = X.T (.et p x) * X.T (.et p y) := by
  obtain ⟨ρ, -, h⟩ := h p
  rw [← h, ← h, ← h, map_mul, map_mul]

namespace PureFor


lemma tens (h : PureFor X w B) (k : PureFor Y u D) :
    PureFor (X.tens Y) (w + u) (B ⊗ₖ D) where
  et := continuousEt_closed.tens h.et k.et
  mhs x γ := (h.mhs x γ).tens (k.mhs x γ)
  pure x γ := (h.pure x γ).tens (k.pure x γ)
  polarization _ γ := ((h.still γ).tens (k.still γ)).polar
  loop_int p δ := by
    obtain ⟨x,hx⟩ := h.loop_int p δ
    obtain ⟨y,hy⟩ := k.loop_int p δ
    exact ⟨glTens (x,y), by rw [map_glTens, hx, hy, RSys.tens_T]⟩
  loop_isom p δ := by
    rw [RSys.tens_T, glTens_val, ← kroneckerMap_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul,
      h.loop_isom, k.loop_isom]
  loop_hod p δ x γ t := by
    simp only [RSys.tens_T, ← map_mul, Prod.mk_mul_mk, h.loop_hod, k.loop_hod]
  horizontal := by
    refine horizontal_of_slide (fun _ γ => (h.still γ).tens (k.still γ)) ?_
    intro x γ
    obtain ⟨F,U,hU,hF,qF⟩ := h.horizontal x γ
    obtain ⟨G,W,hW,hG,qG⟩ := k.horizontal x γ
    refine ⟨_, U ∩ W, Filter.inter_mem hU hW, (slide_of_horizontal hF).bilin
      (slide_of_horizontal hG) vecTensor, ?_⟩
    intro y q hq
    rw [← qF y q (fun _ h => (hq h).1), ← qG y q (fun _ h => (hq h).2)]

    exact funext ((h.mhs y (γ.trans (.mk q))).exhausts.tens_F (k.mhs y _).exhausts)

lemma dual (h : PureFor X w B) : PureFor X.dual (-w) B⁻¹ᵀ where
  et := continuousEt_closed.dual h.et
  mhs x γ := (h.mhs x γ).dual
  pure x γ := (h.pure x γ).dual
  polarization _ γ := (h.still γ).dual.polar
  loop_int p δ := by
    obtain ⟨x,hx⟩ := h.loop_int p δ
    exact ⟨glDual x, by rw [map_glDual, hx, RSys.dual_T]⟩
  loop_isom p δ := by
    rw [RSys.dual_T, glDual_val, GeneralLinearGroup.coe_inv]
    simpa only [Matrix.mul_inv_rev, transpose_mul, ← transpose_nonsing_inv, transpose_transpose,
      Matrix.mul_assoc] using congrArg (fun A => A⁻¹ᵀ) (h.loop_isom p δ)
  loop_hod p δ x γ t := by simp only [RSys.dual_T, ← map_mul, h.loop_hod]
  horizontal := by
    refine horizontal_of_slide (fun _ γ => (h.still γ).dual) ?_
    intro x γ
    obtain ⟨F,U,hU,hF,qF⟩ := h.horizontal x γ
    refine ⟨_, U, hU, (slide_of_horizontal hF).shift B.mulVecLin w, ?_⟩
    intro y q hq
    beta_reduce
    rw [← qF y q hq]
    exact funext (h.still (γ.trans (.mk q))).F_dual

end PureFor

open Filter

lemma pure_unit : Pure (RSys.unit ⊤ V.Port) 0 := by
  obtain ⟨B,h⟩ := RSys.unit_polarizable ⊤ weilParam
  refine ⟨B, {
    et := continuousEt_closed.unit
    mhs := fun _ _ => (RSys.tensorClosed_isMHS _ _).unit
    pure := fun _ _ => RSys.unit_pureWeight _ _
    polarization := by intro _ _; rw [line_zero]; exact h
    loop_int := fun _ _ => ⟨1, map_one _⟩
    loop_isom := by simp
    loop_hod := by simp
    horizontal := fun _ _ =>
      ⟨fun _ => (RSys.unit ⊤ HT).F id, _, univ_mem, ?_, fun _ _ _ => rfl⟩
  }⟩
  exact ⟨fun _ => .of_forall fun _ => le_rfl,
    fun _ _ h => ⟨fun _ => _, ⟨analyticAt_const, .of_forall fun _ => h⟩, rfl, by simp⟩⟩

lemma Pure.tens (h : Pure X w) (k : Pure Y u) : Pure (X.tens Y) (w + u) :=
  h.elim fun _ h => k.elim fun _ k => ⟨_, h.tens k⟩

lemma Pure.dual (h : Pure X w) : Pure X.dual (-w) :=
  h.elim fun _ h => ⟨_, h.dual⟩

end OAI.NumberTheory.Transcendence.MumfordTate.Spec.View
