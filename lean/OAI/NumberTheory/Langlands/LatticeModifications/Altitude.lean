module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.YearInk
public import OAI.NumberTheory.Langlands.LatticeModifications.Throne

/-!
# Altitude of a posed photograph

Direct gloss of quote and line prices.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Altitude
open Wall AG Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Lander Custodian Author
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {V : Vox R p C} {x : Tape P V} {b : Album x U}
  (a : b.Snap) (j : ℕ) (f : Face)
  {g : Rise l Unit} {D : Diadem g} (k : Crown D) (z : g.Tags)
  (X : D.Rig)

local notation "pose" => a.joint j f (k.table z)
local notation "Q" => Author.Album.Snap.Photo.counter pose X

/-- Vertical divisor of yaw c. The fee divisor of the corresponding label
(`Counter.fee_label`) at *any* width. -/
abbrev twist (c : (Q).Yaw) : VDivR X.farm.param :=
  (Q).costs.cost (qr c)

theorem class_label (hx : (pose).stage.book.ok X) (w) (c : (Q).Yaw) :
    (Q).H (qr ((Q).ledger.label w c)) =
      k.price X hx (g.split (g.one (a.t.sched.paint f (qr (f.pack w)))))
      - X.farm.cl (twist a j f k z X c) := by
  rw [Counter.H_apply, Counter.width_qr, Counter.width_label]
  exact congrArg (· - _) (k.table_price z f _ X hx _)

variable (P₀ : (g.solo z).Pair)

abbrev pilots : g.Sites z := fun _ => P₀

abbrev Frames : Type := (g.scene g.base z).Framed

abbrev Basis (v : Frames z) : Prop :=
  v.strings = Rise.strings g.base (pilots z P₀)

omit [GenericKit] in
theorem basis : ∃ v, Basis z P₀ v := Scene.strings_surjective _

abbrev Touch (v : Frames z) (x : X.M.space l.field.ring) : Prop :=
  X.M.Arrived X.r D.stamp.t v.pilot (g.stone z (pilots z P₀)) x

omit [GenericKit] in
include k in
theorem touch (hz : D.Fits z) (v : Frames z) :
    ∃! x, Touch z X P₀ v x :=
  (k.cal hz X).unique ..

theorem altitude (hz : D.Fits z) (v : Frames z) (hv : Basis z P₀ v)
    {x} (hx : Touch z X P₀ v x) (c : (Q).Yaw) :
    (pose).quotePair X c P₀ =
      -Real.log ‖D.stamp.t‖ •
        (hx.touch D.stamp.positive).eval (twist a j f k z X c) := by
  change X.M.measure X.r D.stamp.t (g.costume z (pilots z P₀)).pilot
    (g.stone z (pilots z P₀)) (twist a j f k z X c) = _
  rw [(k.cal hz X).reads v.strings _ _ ((Scene.costume_strings ..).trans hv.symm),
    (k.cal hz X).read_spec v hx]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Altitude
