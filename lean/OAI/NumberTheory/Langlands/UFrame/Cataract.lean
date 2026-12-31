module
public import OAI.NumberTheory.Langlands.Brew
public import OAI.NumberTheory.Langlands.Wires.Window
public import OAI.NumberTheory.Langlands.ULPlan.Fun

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.UFrame
open Depths Win Filter Topology
open scoped Ac

variable [Serre.Available.{0}] [Brew] {I : Type} (U : UFrame I) (P : Cloud) (w : ℝ)

local notation "J" => U.jar (fun _ => P)
local notation "B" => U.brew (fun _ => P)


omit [Serre.Available] [Brew] in
lemma cataract_ok (X : Win P.C w) : (J).ok (fun _ => incl X) := by
  obtain ⟨Y, f, hf⟩ := P.W.panel_covers w X
  exact (J).ok_epic (fun _ => incl.map f) (fun _ => (incl_exact ..).map_epic hf)
    (U.jar_ok_eval (fun _ => P) w (U.bconst P Y))

def cataractBase : AF (Win P.C w) (B).C :=
  (J).into (fun _ => incl) (U.cataract_ok P w)

lemma cataractBase_exact : (U.cataractBase P w).Exact :=
  (J).into_exact (fun _ => incl) _ (.of_forall fun _ => incl_exact ..)

lemma cataractBase_killed (X : Win P.C w) : Killed w (U.cataractBase P w X) := by
  obtain ⟨Y, f, hf⟩ := P.W.panel_covers w X
  have e : Killed w (U.cataractBase P w (P.W.panel w Y)) :=
    Win.killed ((B).W.panel w (U.bconst P Y))
  exact e.epic ((U.cataractBase_exact P w).map_epic hf)

/-- Constant-width diagonal, landing in the brewed window. -/
def cataract : AF (Win P.C w) (Win (B).C w) :=
  Win.lift _ (U.cataractBase_killed P w)

theorem cataract_exact : (U.cataract P w).Exact :=
  Win.lift_exact _ (U.cataractBase_exact P w)

lemma cataract_len (X : Win P.C w) :
    len _ (U.cataract P w X) = len _ X :=
  tendsto_nhds_unique (U.brew_transfers (fun _ => P) (U.cataractBase P w X)) tendsto_const_nhds

lemma cataract_panel (X : P.N) :
    U.cataract P w (P.W.panel w X) = (B).W.panel w (U.bconst P X) := rfl

lemma cataract_coeff (X Y : P.N) (f : P.W.Mat X Y) :
    (U.cataract P w).map (P.W.paneCoeff le_rfl f) =
      (B).W.paneCoeff le_rfl
        (U.bmat _ (U.bconst P X) (U.bconst P Y) (fun _ => f)) :=
  (U.coeff_bmat (fun _ => P) (U.bconst P X) (U.bconst P Y) (fun _ => f) w).symm

end OAI.NumberTheory.Langlands.UFrame
