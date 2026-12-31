module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal
public import OAI.NumberTheory.Langlands.Tilt.TiltClosed
public import OAI.NumberTheory.Langlands.WaveChoir
public import OAI.NumberTheory.Langlands.FBLMSCell
public import OAI.NumberTheory.Langlands.BLWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Snapshot
public import OAI.NumberTheory.Langlands.Digit.Moves

/-!
# Stage for a sweep

A joint Jensen context with the literal section property, marking
all physical digit tests. For blades the dynamic background will have
to be marked in the same context.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vocal

open CategoryTheory.Langlands

open Lab EN ArithmeticIntersections.Reel BLine
open scoped Ac

variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
variable {K : LabelKit} {G : Geo K} {R : RateAtlas K} {p : Nat.Primes}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable {r : KitRep K (FB C)} (a : Vocal r G) (q : Choir R G p)
local notation "Ω" => Tilt p.val (Cp p.val)

abbrev onRow {A : Lab K} (h : FB.Active (r.wire A)) (x : State G A) :
    FB.system C h.row :=
  h.row.asCell.symm (a.draw x)

/-- Physical motions are marked. -/
def Motions (S : Study Ω) (V : Set (BLine Ω)) (g : Rack.Gens (FB.system C) Ω) : Prop :=
  ∀ (w : PosReal) (D : ALab finiteKit) [Digit.PPower p.val D]
    (u : Ω → Digit.DShell p.val D), Digit.MovesOn S V u →
    ∀ h, Jensen.MarkOn (FB.system C) V g
      (fun z => a.onRow h (repeated ((q.model w).read D (u z))))

structure Stage (T : Theater Ω (FB.system C)) : Prop where
  valid : T.Valid
  filmed : T.Filmed
  motions : a.Motions q T.study T.U (T.gens T.U)

/-- Stages available for sweeps. -/
def Runs : Prop :=
  ∀ (S : Study Ω) (V : Set (BLine Ω)), S.Admissible → IsOpen V → V ⊆ S.region →
    ∃ T, a.Stage q T ∧ T.study = S ∧ T.U = V

/-- Stage for the blade estimate. Requires a positive marking
for the background. `BL.ofSb` uses the interval from −H to 0. -/
def Lights (S : Study Ω) (V : Set (BLine Ω)) (H : Ω → ℝ) (Z : FB C) (b : (v : Ω) → Sb (win (H v) Z)) : Prop :=
  S.Admissible → IsOpen V → V ⊆ S.region → HarmOn V H →
    (∃ A : ℝ, ∀ v, pt v ∈ V → H v ∈ Set.Ioc 0 A) →
    ∃ T, a.Stage q T ∧ T.study = S ∧ T.U = V ∧
      ∀ h : FB.Active Z, T.Pos (fun v => h.row.point (BL.ofSb (b v)))

end OAI.NumberTheory.Langlands.LatticeModifications.Vocal
