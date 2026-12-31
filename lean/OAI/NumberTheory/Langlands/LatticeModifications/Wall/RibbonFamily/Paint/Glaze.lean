module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Summon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Shade
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Board

/-!
# Reframe an actual sample onto the isolated slice
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Paint

set_option autoImplicit false
open _root_.CategoryTheory Filter AG Space Layer Shape

variable {R : Roster} {S : Shape R}

open Axle
variable {F : FieldOver R.toGround} {D : Setting R} {m : ℕ}

public abbrev low (m : ℕ) (x : S.atlas ⊤ F.ring) : S.atlas m F.ring :=
  (S.forget le_top).app x

lemma move (ab : Abundant S m)
    {b : Badge S R.home} (x : S.atlas ⊤ F.ring)
    (mem : spot ((S.atlas m).map F.red (low m x)) ∈ b.shade m) :
    ∃ (g : S.Actor m F.ring) (hg : g.Fits 0),
      (S.atlas m).map F.red (hg.act (low m x)) = b.low m := by
  rw [low, ← Hom.naturality] at mem
  obtain ⟨c,hc,e⟩ := ab _ _ mem
  have w := hc.inv.map_zero (fromBase F.ring)
  refine ⟨_, w.lower le_top, ?_⟩
  rw [low, ← w.forget_act, ← Hom.naturality, w.map_act_zero, ← e]
  refine congrArg (S.forget _).app ?_
  refine (Actor.Fits.act_mul _ _ _).symm.trans ?_
  have con {d d' : S.Actor ⊤ R.home} {hd : d.Fits 0} {hd' : d'.Fits 0}
      (eq : d = d') : hd.act b.data = hd'.act b.data := by cases eq; rfl
  refine (con ?_).trans (Actor.Fits.act_one ..)
  rw [← Actor.map_comp,fromBase_comp,fromBase_baseAlg,Actor.map_id,inv_mul_cancel]

lemma contour [NeZero m] (ab : Abundant S m) (take : Takes S)
    {b : Badge S R.home} {f : land S ⟶ S.atlas ⊤} (hair : Hair b f m)
    (x : S.atlas ⊤ F.ring) (mem : spot ((S.atlas m).map F.red (low m x)) ∈ b.shade m) :
    ∃ (z : land S F.ring) (g : S.Actor m F.ring) (hg : g.Fits 0),
      (land S).map F.red z = zero S ∧ hg.act (low m x) = low m (f.app z) := by
  obtain ⟨g,hg,h⟩ := move ab x mem
  obtain ⟨w,e,r⟩ := take hair _ (h.trans hair.first.symm)
  exact ⟨w.1,_,(wing_fits _ w.2).mul hg,congrArg Prod.fst r,
    (Actor.Fits.act_mul _ _ _).trans ((Reframe.fan_eq ..).mp e).symm⟩

variable {r : Reading D (plain S m)} {t : unitBall F.K} {u : R.line F.ring}
  {h : VHeight ((plain S m).param 0)}

public lemma invariant {N : Precision S} (inv : AtNudge t h N 0)
    (hu : core.proj R.p _ u = (t : F.ring)) (ne : core.proj R.p _ u ≠ 0)
    {g : S.Actor m F.ring} (hg : g.Fits 0) {x y : S.atlas m F.ring} (e : hg.act x = y) :
    h F.naturalEnv ⟨(u,x),ne⟩ = h F.naturalEnv ⟨(u,y),ne⟩ := by
  have eq : (0 : Trait S).nudge N 0 u 0 = 0 := (Trait.nudge_zero ..).trans (Trait.zero_eval _)
  have fit : g.Fits ((0 : Trait S).nudge N 0 u 0) := eq.symm ▸ hg
  trans h F.naturalEnv ⟨(u,fit.act x),ne⟩
  · exact (inv (u,x) hu 0 g fit ne ne).symm
  rw [(Actor.Fits.act_congr _ eq).trans e]

lemma pick (ht : ‖t‖ < 1) (hu : core.proj R.p _ u = (t : F.ring))
    (r : Reading D (plain S m)) (b : Badge S R.home) (d) (x : S.atlas m F.ring)
    (hx : (S.atlas m).map F.red x = b.low m) :
    (plain S m).space.map F.red (u,x) = (plain S m).spIncl.app (r.pick b.inspector d) :=
  Prod.ext ((red_time ht u hu).trans (r.pick b.inspector d).2.symm)
    (hx.trans (r.base b.inspector d).symm)

public lemma arrived (ht : ‖t‖ < 1) (hu : core.proj R.p _ u = (t : F.ring))
    (r : Reading D (plain S m)) (p : Pilot S F) (d) :
    r.Arrived t p d (u,low m p.data) := by
  refine ⟨hu,rfl,pick ht hu _ _ _ _ ?_⟩
  rw [low, ← Hom.naturality,p.red]; rfl

public lemma glaze [NeZero m] (ab : Abundant S m) (take : Takes S)
    {a : Axle D S} (hair : Hair a.b a.draw m) (turn : a.Turns ⟨_,r⟩ 0 h)
    {s f} (w : a.Weather t s f) {d} (hd : d ∈ a.window)
    (hu : core.proj R.p _ u = (t : F.ring)) (ne : core.proj R.p _ u ≠ 0)
    (x : S.atlas ⊤ F.ring) (on : h F.naturalEnv ⟨(u,low m x),ne⟩ ≠ 0) :
    ∃ (z : land S F.ring) (g : S.Actor m F.ring) (hg : g.Fits 0),
      hg.act (low m x) = low m (a.draw.app z) ∧
      h F.naturalEnv ⟨(u,low m x),ne⟩ = a.poly F.naturalEnv ⟨(u,z),ne⟩ := by
  have mem := turn.support _ _ _ on
  erw [center_red,spot_map] at mem
  obtain ⟨z,g,hg,rz,e⟩ := contour ab take hair x mem
  refine ⟨z,g,hg,e,(invariant (turn.nudge w (fun _ => none)) hu ne hg e).trans ?_⟩
  refine turn.wet F.naturalEnv (u,low m (a.draw.app z)) ne d z ?_ hd ?_ rfl
  · erw [center_red]
    refine congrArg spot (pick w.small hu r a.b d _ ?_)
    change (S.atlas m).map F.red ((stub m a.draw).app z) = _
    rw [← Hom.naturality,rz,hair.starts]
  · rw [center_red,rz]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Paint
