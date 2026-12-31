module

public import OAI.NumberTheory.Langlands.CloseResolution
public import OAI.NumberTheory.Langlands.WireSys.Sub.Intertwine

/-!
# Completion as lifted inclusion

Any models describing the same system at the same completion setting
are based equivalent by lifting the identity in both directions.

From uncompleted to completed one uses the same lift condition for
the completion inclusion. Actual completion has this property;
likewise lift compositions.
-/

public section

namespace OAI.NumberTheory.Langlands.WireSys.Sub

open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor] {U V W : R.wires.Sub}
  {H : U.sys.ArithModel} {c : Bool}

theorem LiftIncl.seq {K : V.sys.ArithModel} {J : W.sys.ArithModel}
    {f : U ≤ V} {g : V ≤ W} {m n}
    (hm : LiftIncl H K f m) (hn : LiftIncl K J g n) :
    LiftIncl H J (le_trans f g) (m.seq n) :=
  ArithModel.Lifts.seq hm hn

theorem inverse_liftIncl [BasedUniqueAPI] {K : U.sys.ArithModel}
    (v : U.Describes c H) {m n} (hm : LiftIncl H K le_rfl m) (hn : LiftIncl K H le_rfl n) :
    Nonempty (((m.seq n).toBasedTMap).Iso (.id H.F)) :=
  v.iso (LiftIncl.seq hm hn).scaled H.scaledLift_id

theorem Describes.completion
    (v : U.Describes false H) {P : H.R.FormCompletion} (w : P.Valid) :
    U.Describes true (H.completeModel P) ∧
    LiftIncl H (H.completeModel P) le_rfl (H.completeMap P) :=
  ⟨⟨ArithModel.completeModel_full v.full,
    ArithModel.completeModel_generates w v.generates,
    fun _ => w.complete,
    fun p => (ArithModel.completeModel_d w p).trans (v.d_eq p)⟩,
    ArithModel.completeMap_lifts⟩

theorem exists_describes [ResolutionAPI false] [HaveFormCompletion]
    (U : R.wires.Sub) (c : Bool) : ∃ H, U.Describes c H := by
  have v : (U.horiz false).Valid false := U.horiz_valid _ (by simp)
  cases c
  · exact ⟨_, v.describes⟩
  · exact ⟨_, (v.describes.completion (HaveFormCompletion.valid _)).1⟩

variable [BasedLiftAPI c] [BasedTestAPI]

/-- Realize into the ambient arithmetic whenever expected. -/
theorem Describes.realizes (v : U.Describes c H) (hc : c = true → R.FormComplete) :
    ∃ m, ArithModel.Resolution.Valid (M := U.arithModel) ⟨H, m⟩ c :=
  v.resolution _ hc (fun _ _ => rfl)

/-- Realize into completed ambient arithmetic (same generic category). -/
theorem Describes.realizes_completed (v : U.Describes c H)
    {P : R.FormCompletion} (w : P.Valid) :
    ∃ m, ArithModel.Resolution.Valid (M := U.arithModel.completeModel P) ⟨H, m⟩ c :=
  v.resolution _ (fun _ => w.complete) (fun _ p => ArithModel.completeModel_d w p)

end OAI.NumberTheory.Langlands.WireSys.Sub
