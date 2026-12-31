module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.BeatTour
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Panel
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalFixedAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.DrillBeat

/-!
# Sound check

For a passage to the very same ambient arithmetic, suppose a dense
set of probes in the height space carry over as themselves. If there
is a drill without drift and vertical renewal applies, we can identify
the renewed vectors literally within the ambient Hilbert space.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections ED
open scoped InnerProductSpace
open Filter Topology Arith
attribute [local instance] InnerProductSpace.complexToReal

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {H : Submodule ℂ E} {S : Set H}

private theorem hear {x : E} {y : H} (hd : Dense S)
    (h : ∀ z ∈ S, ⟪x, (z : E)⟫_ℝ = ⟪y, z⟫_ℝ)
    (hx : x ∈ H ∨ ‖x‖ = ‖y‖) :
    x = y := by
  have g : ∀ z : H, ⟪x, (z : E)⟫_ℝ = ⟪y, z⟫_ℝ := by
    intro z
    exact closure_minimal (fun z => h z)
      (isClosed_eq (continuous_const.inner continuous_subtype_val)
        (continuous_const.inner continuous_id)) (hd z)
  rcases hx with hx | hx
  · exact congrArg Subtype.val
      (show (⟨x, hx⟩ : H) = y from ext_inner_right ℝ g)
  · rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, hx,
      g, real_inner_self_eq_norm_sq]
    change _ + ‖y‖ ^ 2 = _
    ring

end

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ} {I : Type} {U : UFrame I}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {d : Type} [Fintype d]

/-- A dense supply of stable probes. -/
@[expose] def Soundcheck (p : Passage U (fun _ => R) R)
    (m : PrimeMotion P G) (s : Scalar R) (c : Bool) : Prop :=
  Dense {y : m.height s c | ∃ B : Diagram Unit R.B,
    Ringing p s B (fun _ => B) ∧ s.vec B 1 = y.val}

/-- Produce fixed witnesses for the list. -/
structure Encore (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R)
    (c : Bool) (v : (d → ℂ) →ₗ[ℂ] m.height s c) : Prop where
  parade : ∃ F : Parade P L G d, F.Realizes l m s v
  ambient :
    ∃ A, s.Horizontal A ∧ (∀ x, s.vec A x = (v x).val) ∧
      ∀ W, Bundle.Firm (R := R) (A W) (score v W)

variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {p : Passage U (fun _ => R) R} {f : Map R R}
variable {c : Bool} {v : (d → ℂ) →ₗ[ℂ] m.height s c}

local notation "V" => m.heightRep s c
local notation "J" => (fun _ : I => encoder m s c 1)

omit [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] in
private theorem probe {y : m.height s c} {B : Diagram Unit R.B}
    (k : Ringing p s B (fun _ => B)) (e : s.vec B 1 = y.val) :
    Matches p s s J B 1 y := by
  obtain ⟨i⟩ := U.f.nonempty_of_neBot
  exact ⟨k.2 i, _, k, (fun _ => y), tendsto_const_nhds,
    fun _ => e.trans (encoder_one y).symm⟩

variable [Division.Laws] [PencilExtension.{0}] [U.CI] [LiftRules p] [VerticalAPI]

theorem encore (h : Host l m s)
    (r : ScalarRunner p f l m s l m s) (k : Soundcheck p m s c)
    {D} (b : Beat U.f s V J v (D : Raise I m c d)) :
    Encore l m s c v := by
  have pitch := pitch_of_runner r
  obtain ⟨A,a,matchA⟩ := b.tour pitch
  obtain ⟨F,j⟩ := VerticalAPI.renewal r a.valid
  have g := h.guest j.toValid
  refine ⟨⟨F,j.toValid,j.shift_eq.trans a.shift, ?_⟩,
    A,a.horizontal, ?_, fun W => (a.shift ▸ a.firm W)⟩
  · intro w f hf hp x
    refine hear k ?_ (.inl ((m.height s c).smul_mem _ (g.slot_mem c w hf hp x)))
    rintro y ⟨B,hb,e⟩
    have t : TourTest p s V v D y (s.vec B 1) := by
      have e₁ : GaussRat.toComplex ∘ (1 : Unit → GaussRat) = 1 := by ext; simp
      rw [← e₁]
      exact b.test pitch 1 (by rw [e₁]; exact probe hb e)
    rw [← e, Complex.coe_smul, real_inner_smul_left]
    exact t.pay j w hf hp x
  · intro x
    refine hear k ?_ (.inr (a.norm x))
    rintro y ⟨B,hb,e⟩
    rw [← e]
    exact congrArg Complex.re ((matchA x).inner (probe hb e) pitch)

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
