module

public import OAI.NumberTheory.Langlands.LatticeModifications.AuthRect.Clause
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.StepBank
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.StepBankOps
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RectApprox
import OAI.NumberTheory.Langlands.Length.SbDist
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Rectangular approximation in a rank step

Paper 4, `pairing:396`. For countably many families in a rank step with CI ultrafilter,
vanishing-error rectangular approximation is exactly stepBank with error 0,
and likewise for bounds on limiting errors. Even with shared padding batteries.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.AuthRect

open Pair
open scoped Ac
open Filter Topology

abbrev Battery (C : Ac) [Abel C] [Measured C] := {B : C // len C B = 1}

variable {I : Type} {U : UFrame I} {A : I → Ac.{0}}
  [∀ i, Abel (A i)] [∀ i, Measured (A i)] [∀ i, Tensor (A i)]

/-- Componentwise PP approximation after padding, with limiting error at most e. -/
def Approx (U : UFrame I) (L R : ∀ i, Battery (A i))
    {X Y : ∀ i, A i} (w : ∀ i, Sb (X i ⊗ₒ Y i)) (e : ℝ) : Prop :=
  ∃ v : ∀ i, Sb (((L i).1 ⊗ₒ X i) ⊗ₒ Y i ⊗ₒ (R i).1), (∀ i, Clause (v i)) ∧
    ∃ d, 0 ≤ d ∧ d ≤ e ∧
      Tendsto (fun i => (len (A i)).sbDist (padR (R i).1 (padL (L i).1 (w i))) (v i))
        U.f (𝓝 d)

variable [∀ i, TensorMeasured (A i)] [Serre.Available.{0}]
  {e : ℝ}

section
variable (X Y : (U.ranked A).cat)

/-- Single-family criterion with slack in the error. Batteries here needn't be
predetermined. It suffices to give the approximations for any one representative
`w` of the step cut. No saturation needed. -/
theorem stepBank_iff_eventually (w : ∀ i, Sb (X.rep i ⊗ₒ Y.rep i)) :
    stepBank U A ((U.ranked A).sub (X ⊗ₒ Y) w) e ↔
    ∀ d > e, ∀ᶠ i in U.f, ∃ L R : Battery (A i), ∃ V, Clause V ∧
      (len (A i)).sbDist (padR R.1 (padL L.1 (w i))) V ≤ d := by
  constructor
  · intro h d hd
    obtain ⟨d', l, u⟩ := exists_between hd
    filter_upwards [h w rfl d' l] with i hi
    obtain ⟨L, R, hL, hR, V, hV, le⟩ := hi d u
    exact ⟨⟨L, hL⟩, ⟨R, hR⟩, V, rect_iff_clause.mp hV, le⟩
  · intro h
    refine stepBank.of_rep w (fun d hd => ?_)
    filter_upwards [h d hd] with i hi
    obtain ⟨L, R, V, hV, le⟩ := hi
    exact fun _ lt => ⟨_, _, L.2, R.2, V, hV.rect, le.trans lt.le⟩

theorem stepBank_of_approx {L R : ∀ i, Battery (A i)}
    (w : ∀ i, Sb (X.rep i ⊗ₒ Y.rep i)) (h : Approx U L R w e) :
    stepBank U A ((U.ranked A).sub (X ⊗ₒ Y) w) e := by
  rw [stepBank_iff_eventually]
  intro d hd
  obtain ⟨v, hv, _, _, le, t⟩ := h
  filter_upwards [t.eventually_le_const (le.trans_lt hd)] with i hi
  exact ⟨L i, R i, v i, hv i, hi⟩

private theorem mk_approx (w : ∀ i, Sb (X.rep i ⊗ₒ Y.rep i))
    (L R : ∀ i, Battery (A i)) {d : I → ℝ} (t : Tendsto d U.f (𝓝 e))
    (h : ∀ᶠ i in U.f, RectPair (L i).1 (R i).1 (w i) (d i)) :
    Approx U L R w e := by
  let battery (B : ∀ i, Battery (A i)) : (U.ranked A).cat :=
    (U.ranked A).obj (fun i => (B i).1) ⟨1, Eventually.of_forall fun i => (B i).2.le⟩
  let z := (battery L ⊗ₒ X) ⊗ₒ Y ⊗ₒ battery R
  let s (i) := padR (R i).1 (padL (L i).1 (w i))
  let good (i : I) :=
    {v : Sb (((L i).1 ⊗ₒ X.rep i) ⊗ₒ Y.rep i ⊗ₒ (R i).1) // Rect v}
  have : ∀ i, Nonempty (good i) := fun _ => ⟨⊤, .top⟩
  have ev : ∀ᶠ i in U.f, ∃ v : good i, (len _).sbDist (s i) v.1 ≤ d i :=
    h.mono fun _ ⟨V, hv, le⟩ => ⟨⟨V, hv⟩, le⟩
  obtain ⟨v, hv⟩ := U.eventually_exists.mp ev
  have r := (U.ranked_transfers A).sbDist z s (fun i => (v i).1)
  exact ⟨_, fun i => rect_iff_clause.mp (v i).2, _, (len _).sbDist_nonneg ..,
    le_of_tendsto_of_tendsto r t hv, r⟩

end

/-- Countable families. There need only be finitely many variables and equations per
formula (compressible via `projected_clause`); no bound e.g. on the length of
the auxiliary objects. In particular this is the rectangular
approximation criterion for fixed masks (zero error). -/
theorem stepBank_countable_iff [U.CI] {J : Type*} [Countable J]
    (X Y : J → (U.ranked A).cat) (w : ∀ j i, Sb ((X j).rep i ⊗ₒ (Y j).rep i))
    (e : J → ℝ) :
    (∀ j, stepBank U A ((U.ranked A).sub (X j ⊗ₒ Y j) (w j)) (e j)) ↔
    ∃ L R : ∀ i, Battery (A i), ∀ j, Approx U L R (w j) (e j) := by
  refine ⟨fun h => ?_, fun ⟨_, _, h⟩ j => stepBank_of_approx _ _ (w j) (h j)⟩
  choose d anti lt t using fun j => exists_seq_strictAnti_tendsto (e j)
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat J
  have key (n : ℕ) : ∀ᶠ i in U.f, ∃ L R : Battery (A i),
      ∀ j, f j ≤ n → RectPair L.1 R.1 (w j i) (d j n) := by
    let S := f ⁻¹' Set.Iic n
    have : Finite S := (Set.finite_Iic n).preimage hf.injOn
    have ev : ∀ᶠ i in U.f, ∀ j : S, RectApprox (w j i) (d j (n + 1)) :=
      eventually_all.mpr fun j => h j _ rfl _ (lt j _)
    filter_upwards [ev] with i hi
    obtain ⟨L, R, hL, hR, hr⟩ := RectApprox.common hi (fun j => anti j (Nat.lt_succ_self n))
    exact ⟨⟨L, hL⟩, ⟨R, hR⟩, fun j hj => hr ⟨j, hj⟩⟩
  obtain ⟨n, t₀, hn⟩ := U.diagonal key
  have : ∀ i, Nonempty (Battery (A i)) := fun _ => ⟨_, len_tUnit _⟩
  obtain ⟨L, hL⟩ := U.eventually_exists.mp (hn.mono fun _ hi => hi _ le_rfl)
  obtain ⟨R, hR⟩ := U.eventually_exists.mp hL
  refine ⟨L, R, fun j => mk_approx _ _ (w j) L R ((t j).comp t₀) ?_⟩
  filter_upwards [hR, tendsto_atTop.mp t₀ (f j)] with _ good le
  exact good j le

theorem stepBank_iff [U.CI] (X Y : (U.ranked A).cat)
    (w : ∀ i, Sb (X.rep i ⊗ₒ Y.rep i)) :
    stepBank U A ((U.ranked A).sub (X ⊗ₒ Y) w) e ↔
    ∃ L R : ∀ i, Battery (A i), Approx U L R w e := by
  simpa only [forall_const] using
    stepBank_countable_iff (fun _ : Unit => X) (fun _ => Y) (fun _ => w) (fun _ => e)

end OAI.NumberTheory.Langlands.LatticeModifications.AuthRect
