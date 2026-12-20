module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Dynamo.AnchorFlat
public import OAI.NumberTheory.RankCircuits.Dynamo.Sight
public import OAI.NumberTheory.RankCircuits.Harp.Unison

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp Square HX Tunnel Crystal.Deck Harp.Instrument
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable (z : Archive) [z.Ukulele]

theorem listener {S : z.Z.Pt} {P : Sync.Play z.Z} {f : Ramp.Profile}
    (b : z.harp.Carillon S P f)
    (c : z.harp.ClearTone S)
    (s : z.harp.ToStrike S P) :
    z.harp.Listener S P f := by
  refine ⟨b,c,s,?_⟩
  intro k r t X a
  have m : Loss.Mute z.sounds (z.harp.peal r t (lash k)) :=
    (z.mute_dense _).add ((z.mute_dense _).smul _)
  simpa only [Weights.E_const] using!
    z.mutual_prox (z.mute_dense a) (m.smul Zoom.δ) .unary (fun _ => X)

end OAI.NumberTheory.RankCircuits.Archive

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open RP

open Crystal.Deck

variable {D} {S : V.Pt} {P : Sync.Play V} {f : Ramp.Profile}
variable {a : Bay}

theorem Anchor.readyPair (q : D.Anchor S a) (l : D.Listener S P f) :
    ∀ {h d}, a.Has h d → ∀ {c : Clocks},
      |ifst c| ≤ 3*Igneous.W^3 → |isnd c| ≤ 3*Igneous.W^3 →
        ∀ {r t}, (both d c).Has r t → D.Touched h.retire r t (D.twin S h d c) := by
  intro h d w c b b' r t e
  have g := q.twin_touched l w (c:=c) (by trop) (by trop)
  rw [both,Fuel.has_pair] at e
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact g.1
  exact g.2

end OAI.NumberTheory.RankCircuits.Harp.Instrument
