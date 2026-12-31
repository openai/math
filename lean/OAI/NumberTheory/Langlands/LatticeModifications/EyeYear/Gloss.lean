module

public import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Table
public import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.File
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pocket
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Marks
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Assay.Token
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI

@[expose] public noncomputable section

/-! # Receipt criteria for positive-year reading -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

open Filter Supply PIT
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG Lab Probe Emission XP Oriel

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}

variable (U F m) {c : Seal.Mode} (w : (x.scene U F m).seed.Obj)
  {B : (x.venue U c F m).C.Obj}
  (f : B ⟶ ((x.scene U F m).gen c).obj w)
  {Y : Mint (bare x U F m).studio.heart}
  (S : (bare x U F m).studio.Sightline F.cone c Y)
  (p : (bare x U F m).test.Packet)
  (r : Receipts (x.machine m) (port U F m w p).box)
  (P : Plate (x.lamp m))

/-- Reading on stamped positive tester through specified sightline,
receipt, and plate. -/
def Glance :=
  ∃ (l : (bare x U F m).roll.live w p)
    (h : Ok U m (port U F m w p).box),
    r.Valid U ∧
    Same (((bare x U F m).studio.seen F.cone c Y p).map f ≫ mark U F m c Y S w p l h)
      (Y.up.map (price P r h).incl)

/-- Official receipt agreement (need only agree at its ordinary terms). -/
abbrev Matches (t : Narrow x) (a y : ℚ) :=
  Staple (m.station U F) (portStamp (bare x U F m) w p) r P ((t.duo F a m).hi y)

variable {U F m w f S p r P}
  {z : Seal.Mode} {y : ℚ}
  (e : Table t U F a m)
include e

lemma Table.glance (hw : Wh t U F a m c z w y f)
    (live : Live F a (peak x U F m w p) y)
    {d} (good : Y.Good d) (v : r.Valid U)
    (cmp : Matches U F m w p r P t a y) :
    Glance U F m w f S p r P := by
  obtain ⟨l,h,b⟩ := e.sees hw good S p live
  have file := e.file ((e.audit w p).floats live.white) v
  exact ⟨l,h,v,by rw [file.eq e.full cmp]; exact b r v⟩

/-- Sufficient criterion. One good mint; then one rank-one test per
high label with receipt reading; agreement local to that receipt.
-/
lemma Table.pin (hc : c.up) (hy : 0 ≤ y)
    {d} (good : Y.Good d)
    (h : ∀ᶠ z' in atTop, ∃ p, label x U F m p = z' ∧
      (bare x U F m).test.rank p = 1 ∧
      ∃ (S : (bare x U F m).studio.Sightline F.cone c Y), ∃ r P,
        Glance U F m w f S p r P ∧ Matches U F m w p r P t a y) :
    Wh t U F a m c z w y f := by
  refine e.sparse hc hy ⟨Y,d,good,?_⟩
  filter_upwards [h] with z ⟨p,j,k,S,r,P,⟨l,h,v,b⟩,cmp⟩
  have file := e.file ((e.audit w p).floats l) v
  rw [file.eq e.full cmp] at b
  exact ⟨p,j,k,S,l,h,r,v,b⟩

end OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

/-! # Single plain word receipt -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

open Filter Supply PIT
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false

/-- Penny: fee insertion identity everywhere;
valid on receipts with eventually all-plain terms.
-/
abbrev penny {I} (M : Machine I) (q : Batch M.N) : Receipts M q :=
  fun i j => Slip.penny M i (q.words i j)

open _root_.CategoryTheory DG Lab Probe Emission XP Oriel

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}

lemma Register.penny (e : Register x U F m) (w)
    (plain : ∀ᶠ i in U.f, ((stem (bare x U F m) w).w i).Plain)
    (z : F → ℚ) (hz : 0 ≤ z) :
    ∃ p : Filament x U F m, label x U F m p.pkt = z ∧
      (bare x U F m).test.rank p.pkt = 1 ∧
      Receipts.Valid U (penny _ (port U F m w p.pkt).box) := by
  obtain ⟨p,j,k,u⟩ := e.filament z
  refine ⟨p,j,k,?_⟩
  filter_upwards [plain,u hz,(e.audit w p.pkt).word] with i b c d s
  apply Slip.penny_valid
  obtain ⟨j,rfl⟩ := (index _ w p.pkt i).surjective s
  erw [d j]
  apply Tokens.Plain.union (Tokens.Plain.union (Marker.plain _) b)
  change (undeg (deg (p.text i))).Plain
  rw [undeg_deg]
  exact c

end OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

/-! # Receipt token credential -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

open Filter Supply PIT
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG Lab Probe Emission XP Oriel

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}

variable {q : Batch (x.machine m).N}

private lemma identity (h : Ok U m q) :
    rail h h (Tape.id _ _) = aid _ := by
  rw [rail, ← (step x U).map_aid (vault U m h)]
  apply congrArg
  funext i
  change (x.lamp m i).eye.map ((Tape.id _ q).fire i) = aid _
  rw [Tape.fire_id]; exact Bench.Eye.map_aid _ _

lemma token_quote {y : ℚ} (k : Assay t U F a m y)
    {w : Qty} (live : Live F a w y)
    (h : Swarm (m.station U F) w q)
    {r} (v : Receipts.Valid U r) :
    (Assay.plate (k.ok h)).hom.push (k.token q) =
      cut t U F a m y (k.ok h) r := by
  rw [k.token_eq]
  apply le_antisymm
  · simpa only [identity,Mor.aid_push] using k.sends live h h le_rfl (k.forms h) v (.id _ _)
  · simpa only [identity,Mor.aid_push] using k.sends live h h le_rfl v (k.forms h) (.id _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.EyeYear
