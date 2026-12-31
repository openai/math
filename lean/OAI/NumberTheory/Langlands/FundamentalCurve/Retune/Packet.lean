module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Tune.Held
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.TransposeD
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Tune.TransposeT
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Actual
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag.Orders

/-! Generators. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

lemma moveEq {A B : Sort*} {f : A → B} (h : Function.Injective f)
    {x y x' y'} (p : f x = x') (q : f y = y') : x = y ↔ x' = y' := by
  rw [← p,← q,h.eq_iff]

lemma seq_surjective {A B : Type*} {f : A → B} (h : Function.Surjective f) :
    Function.Surjective (fun x : ℕ → A => fun i => f (x i)) := by
  intro y
  choose x p using fun i => h (y i)
  exact ⟨x, funext p⟩

mk_iff_of_inductive_prop OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Packet OAI.NumberTheory.Langlands.FundamentalCurve.Retune.packet_spec

open HeckeLFunctions Lift

namespace Tune
variable [Points k] [Points l] {e : Retag k l} {neg : Bool} (t : Tune e neg)
  {D : Display l} [IsSite D] {P : Type} [AddCommGroup P] [Module ℝ P]
  (U : Setup D P) (X : (e.site D).Test)

local notation "U₀" => e.setup U
local notation "Y" => View.obj (e.visit D) X
local notation "d" => U.dec Y

lemma row (s p q x y) :
    (U₀).Row X s p q x y ↔ U.Row Y s p q (t.held d x) (e.merTropic d y) := by
  unfold Setup.Row
  refine ex_proof (e.setup_access ..) fun h _ => ex_of (pbTropic e d).surjective fun a =>
    ex_of (e.ordTropic U s X).surjective fun b =>
      and_congr (t.liftOf ..) (and_congr (e.setup_trace ..) ?_)
  exact moveEq (e.merTropic d).injective rfl
    ((map_sub ..).trans (congrArg₂ _ (merTropic_pb e d a) (e.merTropic_eval U s X h b)))

variable [Lattice P]

lemma packet (s p x y) :
    (U₀).Packet X s p x y ↔
      U.Packet Y s p (fun i => t.held d (x i)) (fun i => e.merTropic d (y i)) := by
  erw [packet_spec,packet_spec]
  refine and_congr .rfl (and_congr (dOk ..) (exists_congr fun _ => ?_))
  exact and_congr .rfl (and_congr .rfl (exists_congr fun _ =>
    and_congr .rfl (and_congr .rfl (forall_congr' fun _ => t.row ..))))

variable [HaveOmega k] [HaveOmega l]

omit [AddCommGroup P] [Module ℝ P] [Lattice P] in
lemma tensor (x) :
    t.transposeT d ((U₀).tensor X x) = U.tensor Y (fun i => t.held d (x i)) := by
  rw [Setup.tensor,Setup.tensor]
  refine (t.transposeT_tsq ..).trans (congrArg _ (funext fun i => t.square_stillQ ..))

lemma gen (x p y) :
    (U₀).Gen X x p y ↔ U.Gen Y (t.transposeT d x) p (transposeD e d y) := by
  unfold Setup.Gen
  refine exists_congr fun _ => ex_of (seq_surjective (t.held d).surjective) fun a =>
    ex_of (seq_surjective (e.merTropic d).surjective) fun b =>
      and_congr (t.packet ..) (and_congr ?_ ?_)
  · exact moveEq (t.transposeT d).injective (t.tensor U X a) rfl
  · exact moveEq (transposeD e d).injective (transposeD_dsym e d b) rfl

end Tune

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
