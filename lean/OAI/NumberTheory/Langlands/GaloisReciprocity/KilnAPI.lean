module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.Valid
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Seam
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Sections

/-!
# Producing peelers with the two-axis product property

The input setup (arithmetic base, tower, backdrop, atlas) is left unchanged.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open FundamentalCurve Filter
open scoped Ac Topology

namespace Backdrop

variable {B : Base} {T : Tower B} (c : Backdrop T) (A : T.Atlas)
variable [B.R.NeutralTensor] [A.Valid]

/-- A piece of the kiln construction is associated to a full-level focus.
Put the width `e` tape in the vertical direction (`y`). Consider the two
cuts on it: the catalyst `N` carried horizontally and the vertical
vanishing kernel at the focus. These are disjoint. And the seam diagonal,
carried horizontally, agrees (up to tensor order) with the space of
sections of the vertical kernel. -/
structure Fired {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (M : (c.seat A).Seam d e)
    (f : Profile T.K) : Prop where
  mass_pos : 0 < f.mass
  disjoint (x y : Bool) (hne : x ≠ y) :
    A.kernel y he f ⊓ T.enter (X := A.wire he) x M.N = ⊥
  sections (x y : Bool) (hne : x ≠ y) :
    (T.prod Bool).map (tBraid _ _).hom (A.sections y hd (A.kernel y he f)) =
      T.enter (X := A.wire hd ⊗ₒ A.wire he) x M.D


/-- The peeler stays paired with focuses tending to zero
in height (profile sup) and support radius. -/
def Kilned (P : (c.seat A).Peeler) : Prop :=
  ∀ ⦃d e : ℝ⦄ (he : 0 < e) (h : e ≤ d), ∃ f : ℕ → Profile T.K,
    (∀ n, c.Fired A (he.le.trans h) he.le (P.seam d e n) (f n)) ∧
    Tendsto f atTop (Profile.thin T.K) ∧
    Tendsto (fun n ↦ (f n).mass / (P.seam d e n).m) atTop (𝓝 1)

end Backdrop

class KilnAPI : Prop where
  kiln {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B}
      [T.Valid] [SecondCountableTopology T.K] (c : Backdrop T) [c.Valid]
      (A : T.Atlas) [A.Valid] [A.Unit] :
    ∃ P : (c.seat A).Peeler, P.Valid ∧ c.Kilned A P

theorem Backdrop.exists_peeler [KilnAPI] {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B}
    [T.Valid] [SecondCountableTopology T.K] (c : Backdrop T) [c.Valid]
    (A : T.Atlas) [A.Valid] [A.Unit] : ∃ P : (c.seat A).Peeler, P.Valid := by
  obtain ⟨P, hv, _⟩ := KilnAPI.kiln c A
  exact ⟨P, hv⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
