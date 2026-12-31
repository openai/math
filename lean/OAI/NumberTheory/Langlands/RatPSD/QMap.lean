module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
public import OAI.NumberTheory.Langlands.RatPSD.Lift

/-!
# Mapping height spaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RatPSD

open FundamentalCurve Forms CategoryTheory

variable {k : Type} [Field k] [Points k] {R S T : CommAlgCat.{0} k}
  (q : RatPSD (Phi R)) (r : RatPSD (Phi S))

/-- Boundedness condition for induced map on completions. -/
def Sends (f : R ⟶ S) : Prop :=
  ∃ c : ℝ, ∀ p, r (Phi.map f p) ≤ c * q p

section

variable {q r} {f : R ⟶ S}

lemma Sends.bound (h : q.Sends r f) : ∃ c, 0 ≤ c ∧ ∀ p, r (Phi.map f p) ≤ c * q p := by
  obtain ⟨c,h⟩ := h
  exact ⟨_, le_max_right c _, fun p =>
    (h p).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (q.nonneg _))⟩

lemma Sends.id (q : RatPSD (Phi R)) : q.Sends q (𝟙 _) := ⟨1, by simp⟩

lemma Sends.comp (h : q.Sends r f) {s : RatPSD (Phi T)} {g : S ⟶ T} (h' : r.Sends s g) :
    q.Sends s (f ≫ g) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,hd,h'⟩ := h'.bound
  refine ⟨d*c, fun p => ?_⟩
  rw [Phi.map_comp, mul_assoc]
  exact (h' _).trans (mul_le_mul_of_nonneg_left (h p) hd)

lemma Sends.norm (h : q.Sends r f) :
    ∃ c, ∀ p, r.norm (Phi.map f p) ≤ c * q.norm p := by
  obtain ⟨c,hc,h⟩ := h.bound
  refine ⟨√c, fun p => ?_⟩
  rw [RatPSD.norm, RatPSD.norm, ← Real.sqrt_mul hc]
  exact Real.sqrt_le_sqrt (h p)

end

variable [q.TurnInvariant] [r.TurnInvariant]

/-- Map on completions, well behaved provided Sends. -/
@[no_expose] def send (f : R ⟶ S) : q.H →L[ℂ] r.H :=
  Classical.epsilon fun u => ∀ p, u (q.of p) = r.of (Phi.map f p)

variable {q r} {f : R ⟶ S}

lemma Sends.of (h : q.Sends r f) (p) :
    q.send r f (q.of p) = r.of (Phi.map f p) := by
  let u := q.map r (Phi.map f)
  obtain ⟨_,hh⟩ := h.norm
  have hu p : u (q.of p) = r.of (Phi.map f p) := q.map_of r hh p
  have hi (x) : u (Complex.I • x) = Complex.I • u x := by
    induction x using q.denseRange_of.induction_on with
    | hp => refine isClosed_eq ?_ ?_ <;> fun_prop
    | ih p =>
      rw [← of_turn, hu, hu, ← of_turn]
      exact congrArg _ (Phi.map_i ..)
  let v : q.H →L[ℂ] r.H := { u with
    map_smul' := by
      intro z x
      change u _ = z • u x
      rw [← Complex.re_add_im z, add_smul, map_add, add_smul, mul_smul, mul_smul]
      simp [hi] }
  unfold send
  exact Classical.epsilon_spec (p := fun w : q.H →L[ℂ] r.H =>
    ∀ p, w (q.of p) = r.of (Phi.map f p)) ⟨v, hu⟩ p

@[simp] lemma send_id (x : q.H) : q.send q (𝟙 _) x = x := by
  induction x using q.denseRange_of.induction_on with
  | hp => exact isClosed_eq (by fun_prop) continuous_id'
  | ih p => rw [(Sends.id _).of, Phi.map_id]

lemma Sends.send_comp (h : q.Sends r f) {s : RatPSD (Phi T)} [s.TurnInvariant]
    {g : S ⟶ T} (h' : r.Sends s g) (x) :
    q.send s (f ≫ g) x = r.send s g (q.send r f x) := by
  induction x using q.denseRange_of.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih p => rw [(h.comp h').of, h.of, h'.of, Phi.map_comp]

lemma send_le {c : ℝ} (h : ∀ p, r (Phi.map f p) ≤ c * q p) (x) :
    ‖q.send r f x‖ ^ 2 ≤ c * ‖x‖ ^ 2 := by
  have h' : q.Sends r f := ⟨_,h⟩
  induction x using q.denseRange_of.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih p => simpa [h'.of] using h p

lemma send_eq {c : ℝ} (h : ∀ p, r (Phi.map f p) = c * q p) (x) :
    ‖q.send r f x‖ ^ 2 = c * ‖x‖ ^ 2 := by
  have h' : q.Sends r f := ⟨_, fun p => (h p).le⟩
  induction x using q.denseRange_of.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih p => simpa [h'.of] using h p

lemma norm_send (h : ∀ p, r (Phi.map f p) = q p) (x) :
    ‖q.send r f x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (_root_.norm_nonneg _) (_root_.norm_nonneg _),
    send_eq (c := 1) (by simpa), one_mul]
