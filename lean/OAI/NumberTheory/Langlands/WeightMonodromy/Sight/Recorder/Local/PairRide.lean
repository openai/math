module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Recorder.Local.Listed
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Tandem
public import OAI.NumberTheory.Langlands.LMS.Stage.PairHall
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Recorder.Local.Ticket

/-!
# Through a builder's initial passive column

Start cell, post office transfer, dry guarantees for conductor points.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open Arrows Rows LMS EN Rack

namespace Recorder.Local

open Geometry.Langlands

variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {n : I → ℝ} {U : Stage C n}
    {ρ : ℝ} {R : Recorder U ρ} {i : I} [Env] [LiftGeo.SolidAPI]
    {p : ℕ} [Fact p.Prime] [Win.RoomAPI]
    [RecognitionAPI.{0}] [AtlasTheory] [AtlasTheorem] [AtlasPrismTheorem]
    [Scene.LiftTheorem] [AR.FillTheorem] [ColumnTheorem] [AR.SatAPI]
    (D : R.Local i p)
    {Ω Ξ : Type} [Finite Ω] [Nonempty Ω] [Finite Ξ] [Nonempty Ξ]
    {hr : U.ht.Rect} (A : Row C)
    (o : (U.builder hr A.grade (R.register (Ω × Ξ))).Output)
    (sm : SmoothingAPI.{0})

local notation "B" => R.back (Ω × Ξ)
local notation "cab'" => D.cab Ω Ξ
local notation "j" => Row.blockFrame A rfl
local notation "k" => Row.blockFrame B rfl
local notation "X" => A.block rfl
local notation "P" => Row.block B rfl
local notation "step" => AR.Ladder.step (AR.Builder.Output.ladder o) 0
local notation "z" => AR.fill (Atlas.ar (U.table A.grade)) X

def booth : U.hall i P :=
  (U.table (B).grade).ar.rooms (U.table _).stationary i P

def cell : Cell step (o.ladder.clock 1) i z (cab').signals :=
  Listing.cell (b := U.builder hr A.grade (R.register (Ω × Ξ)))
    (D.listed Ω Ξ booth sm) o 0 (U.column_clocked _ _) X

variable (hA : A.dim = 1)
    (Q : U.hall i (A.block rfl))
    (S : U.hall i (blockTensor _ _ (A.block rfl) ((R.back (Ω × Ξ)).block rfl)))

private def tandem :
    Tandem («P» := step) (x := z) (i := i)
      (e := o.ladder.clock 0) Q S (D.cell A o sm) where
  l := U.steer j k Q S
  «k» := U.viewRight j k S
  left := U.steer_emb j k Q S hA (by rw [Row.dim_mul, R.dim_back, hA, mul_one])
  right := U.viewRight_emb j k S (by rw [Row.dim_mul, R.dim_back, hA, mul_one])
  l0 := U.steer_zero j k Q S
  k0 := U.viewRight_zero j k S
  lift w u := U.left_see j k Q S u _ ((U.see j Q).apply_symm_apply _).symm
  copy w u := U.right_see j k booth S _ _ (D.lift_copy Ω Ξ booth w u)


variable {G : Type} (r : Slate G (Probe Ω (p := p))) (s : Shot r.q)
    (c : Conductor s.toSplit (U.L i))

include hA

theorem ticket_mail [ProbeAPI] [TransferWorks.{0,0}]
    (ht : D.Ticket Ξ r s c) :
    ∃ F : CellFlow step i z r s, (D.cell A o sm).Mail (cab').bank r s F ∧
      ∀ a b, c.Has (A := A) a b →
        Clears (e := o.ladder.clock 0) (Q := Q) F
          (fun m => U.see j Q (a m)) (U.see j Q b) := by
  obtain ⟨T,hT⟩ := c.exists_ark (A * B)
  let W := U.table (A.grade * (B).grade)
  let E := blockTensor A.grade (B).grade X P
  let J := W.ar.rooms W.stationary i E
  let ev := U.see ((j).tensor k) J
  let T' := T.send ev (U.see_shift _ _) (U.rk_see _ _
    (by rw [Row.dim_mul, R.dim_back, hA, mul_one]))
  have match' (u v) (h : c.Has u v) :
      T'.map (fun m => ev (u m)) 0 = ev v := by
    have e0 : ev 0 = 0 := U.see_zero _ _
    rw [← e0, Ark.send_map, hT u v h]

  let m := D.tandem A o sm hA Q J
  obtain ⟨F,hF,paid⟩ := m.ride r s T' (fun h hh t ht' =>
    match' _ _ ((c.has_zero A).mul (ht h hh t ht')))
  refine ⟨F,hF,fun a b h => paid _ _ ?_⟩
  have e (x) : m.l (U.see j Q x) = ev ((U.L i).mul x 0) :=
    U.steer_see j k Q J x
  simp_rw [e]
  exact match' _ _ (h.mul (c.has_zero B))

end Recorder.Local
end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
