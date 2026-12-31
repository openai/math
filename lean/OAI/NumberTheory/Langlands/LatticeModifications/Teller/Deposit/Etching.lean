module
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Quartz
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.FaceTime

/-! # Etching a common glass for both annual charges -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
open PIT Supply Wall Emission Peak Cleaver _root_.CategoryTheory DG

variable [Serre.Available.{0}]
  {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {R : Roster} {S : Wall.Shape R}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {P : Counter S F} {D : Deposit (m.station U F) (x.wide p m) P}
  {b : x.Buttons} {j : ℕ → ℕ} {u : x.Daywheel b j m F}
  {H : F → ℚ}

namespace Quartz

variable (q : D.Quartz u)

theorem width (a) :
    ((q.glass H).paid.f.obj a).val.tag.width = F.extend a.level :=
  congrArg (Entry.width (I := I) (D := P.Yaw)) (Atlas.tag_rays F a.level)

theorem width_match (a) :
    ((q.glass H).paid.f.obj a).val.tag.width =
      ((q.glass H).bare.f.obj a).val.tag.width :=
  (q.width a).trans (congrArg Entry.width (Atlas.tag_rays F a.level)).symm

theorem yaw (a) :
    ((q.glass H).paid.f.obj a).val.tag.yaw = 0 :=
  congrArg (Entry.yaw (I := I) (D := P.Yaw)) (Atlas.tag_rays F a.level)
theorem good : (q.glass H).Good where
  sb z := by
    change (north F.plainHead F.rays).route z = z
    rw [north_plain, Face.window_route, Face.route_self]; rfl
  deck :=
    { add := (q.glass H).paid.add
      null := fun x i _ hp => (q.glass H).paid.koszul x i hp
      finite := inferInstanceAs (Finite F)
      yaw := q.yaw
      wide := by
        intro r
        refine ⟨r • H, fun a h => ?_⟩
        change r • F.extend H ≤ ((q.glass H).paid.f.obj a).val.tag.width
        rw [q.width, ← map_smul]
        exact F.extend_mono h }
  width := q.width

theorem geared [Forge.DialLaw] [GridLaw] [Forge.WheelLaw]
    (r : u.Ready U F)
    (a : (x.edict m U F).Basic) :
    Gear.OK U (q.gear H) := by
  have h := ((Forge.WheelLaw.licit a r).ready a).toLive
  refine
    { uses := Forge.DialLaw.uses r a
      id := fun x => h.id x.level
      seq := fun {_ _ _} f g => h.seq f g
      add := fun f g => map_add u.atlas.arrow f g
      go := q.paid.calibrated.go
      records := fun _ => rfl }

end Quartz

theorem Fits.quartz [Forge.DialLaw] [DayLaw] (h : D.Fits b j) (r : u.Ready U F) :
    D.Quartz u :=
  h.daywheel (fun _ v => v) r h.age.choose_spec.atMark

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
