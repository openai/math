module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.StablePull

/-!
# Stable operator height at a level

Exposes `L.St`, `L.stPull`, `Level.stIncl`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open _root_.CategoryTheory Forms TimeGroup

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]

namespace Level

variable (L : T.Level)

abbrev opMeter := L.score.meter B.k

variable [Points B.k]

abbrev St := L.opMeter.St B.model

abbrev stPull (z : L.Z) : L.St →L[ℂ] L.St := L.score.stPull z

/-- Left normalization. -/
def stLeft (z : L.Z) : L.St →L[ℂ] L.St := (√(scale z) : ℂ) • L.stPull z⁻¹

structure Incl (M : T.Level) (f : L.St →L[ℂ] M.St) : Prop where
  norm (x) : ‖f x‖ = ‖x‖
  v {A : CommAlgCat.{0} B.k} {ρ : A →ₐ[B.k] B.model.R} (hr : L.opMeter.Rational ρ) (p : Phi A) :
    f (L.opMeter.v B.model ρ p) = M.opMeter.v B.model ρ p

variable {L} {M N : T.Level}

/-- Inclusion of stable vectors. -/
def stIncl (_ : L ≤ M) : L.St →L[ℂ] M.St :=
  open Classical in if h : ∃ f, L.Incl M f then h.choose else 0

lemma stIncl_of (h : L ≤ M) (he : ∃ f, L.Incl M f) : L.Incl M (stIncl h) := by
  rw [stIncl, dite_eq_left he]
  exact he.choose_spec

variable (L)

class Stable [L.CoreScores] : Prop where
  hasSt : L.opMeter.HasSt B.model
  hasStPull : L.score.HasStPull
  wireStable : L.frame.WireStable L.opMeter

attribute [instance] Stable.hasSt Stable.hasStPull
export Stable (wireStable)

variable [L.CoreScores] [L.Stable]

lemma stPull_one (x : L.St) : L.stPull 1 x = x := L.score.stPull_one _

lemma norm_stPull (z : L.Z) (x : L.St) :
    ‖L.stPull z x‖ = √(scale z) * ‖x‖ := L.score.norm_stPull _ _

lemma stPull_mul (z w : L.Z) (x : L.St) :
    L.stPull (z*w) x = L.stPull w (L.stPull z x) := L.score.stPull_mul _ _ _

omit [L.CoreScores] [L.Stable] in
lemma stLeft_apply (z : L.Z) (x : L.St) :
    L.stLeft z x = (√(scale z) : ℂ) • L.stPull z⁻¹ x := rfl

lemma stLeft_one (x : L.St) : L.stLeft 1 x = x := by simp [stLeft_apply, stPull_one]

lemma norm_stLeft (z : L.Z) (x : L.St) : ‖L.stLeft z x‖ = ‖x‖ := by
  rw [stLeft_apply, norm_smul, norm_stPull, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    scale_inv, Real.sqrt_inv, mul_inv_cancel_left₀]
  exact (Real.sqrt_pos_of_pos (scale_pos z)).ne'

lemma stLeft_mul (z w : L.Z) (x : L.St) :
    L.stLeft (z*w) x = L.stLeft z (L.stLeft w x) := by
  rw [stLeft_apply, stLeft_apply, stLeft_apply, scale_mul, Real.sqrt_mul (scale_pos _).le,
    Complex.ofReal_mul, mul_smul, map_smul, mul_inv_rev, stPull_mul]

omit [L.CoreScores] [L.Stable] in
lemma stPull_stLeft (z : L.Z) (x : L.St) :
    L.stPull z x = (√(scale z) : ℂ) • L.stLeft z⁻¹ x := by
  rw [stLeft_apply, scale_inv, Real.sqrt_inv, inv_inv, Complex.ofReal_inv, smul_smul,
    mul_inv_cancel₀, one_smul]
  exact_mod_cast (Real.sqrt_pos_of_pos (scale_pos z)).ne'

end Level

open Level

class CoherentSt (T : Tower B) [SecondCountableTopology T.K] [Points B.k] : Prop where
  mono {L M : T.Level} (h : L ≤ M) {x} : L.score.rat x → M.score.rat x
  wire_mono {L M : T.Level} (h : L ≤ M) {X Y : B.R.NG} {f : Mor X Y} :
    L.wires.score.rat f → M.wires.score.rat f
  incl {L M : T.Level} (h : L ≤ M) : L.Incl M (stIncl h)
  pull {L M : T.Level} (h : L ≤ M) (z : M.Z) (x) :
    M.stPull z (stIncl h x) = stIncl h (L.stPull (TimeGroup.map (projOfLE h) z) x)

variable [Points B.k] {L M N : T.Level} [T.CoherentSt]

namespace Level

lemma norm_stIncl (h : L ≤ M) (x) : ‖stIncl h x‖ = ‖x‖ :=
  (CoherentSt.incl h).norm x

lemma stIncl_v (h : L ≤ M) {A : CommAlgCat.{0} B.k} {ρ : A →ₐ[B.k] B.model.R}
    (hr : L.opMeter.Rational ρ) (p : Phi A) :
    stIncl h (L.opMeter.v B.model ρ p) = M.opMeter.v B.model ρ p :=
  (CoherentSt.incl h).v hr p

lemma stIncl_stPull (h : L ≤ M) (z : M.Z) (x) :
    stIncl h (L.stPull (TimeGroup.map (projOfLE h) z) x) = M.stPull z (stIncl h x) :=
  (CoherentSt.pull ..).symm

lemma stIncl_stLeft (h : L ≤ M) (z : M.Z) (x) :
    stIncl h (L.stLeft (TimeGroup.map (projOfLE h) z) x) = M.stLeft z (stIncl h x) := by
  rw [stLeft_apply, stLeft_apply, map_smul, ← map_inv, stIncl_stPull]
  rfl

variable [L.CoreScores]

lemma stIncl_vWire [M.CoreScores] (h : L ≤ M) {X : B.R.NG} (hX : 0 < L.wires.size X)
    {A : CommAlgCat.{0} B.k} {ρ : A →ₐ[B.k] L.wires.End X}
    (hr : (L.wires.meter X).Rational ρ) (p : Phi A) :
    stIncl h (L.frame.vWire L.opMeter X ρ p) = M.frame.vWire M.opMeter X ρ p := by
  have hX' : 0 < M.wires.size X := hX
  simp only [Wires.Frame.vWire, dite_eq_left L.frame_good.toSound, dite_eq_left M.frame_good.toSound,
    dite_eq_left hX, dite_eq_left hX']
  split
  · exact stIncl_v h (L.frame_good.place_rat _ hr) p
  · simp

variable [L.Stable]

lemma stIncl_rfl (x : L.St) : stIncl (L := L) le_rfl x = x := by
  refine closure_minimal ?_ (isClosed_eq (stIncl (L := L) le_rfl).continuous continuous_id)
    (L.opMeter.dense_v B.model x)
  rintro _ ⟨A, ρ, hr, p, rfl⟩
  exact stIncl_v le_rfl hr p

lemma stIncl_trans (h : L ≤ M) (g : M ≤ N) (x : L.St) :
    stIncl g (stIncl h x) = stIncl (h.trans g) x := by
  refine closure_minimal ?_
    (isClosed_eq ((stIncl g).continuous.comp (stIncl h).continuous)
      (stIncl (h.trans g)).continuous)
    (L.opMeter.dense_v B.model x)
  rintro _ ⟨A, ρ, hr, p, rfl⟩
  have h' : M.opMeter.Rational ρ := fun a => CoherentSt.mono h (hr a)
  rw [Set.mem_ofPred, Function.comp_apply, stIncl_v h hr, stIncl_v g h', stIncl_v (h.trans g) hr]

end Level
