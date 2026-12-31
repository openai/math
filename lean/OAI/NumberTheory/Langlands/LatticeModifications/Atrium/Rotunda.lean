module

public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Beaming.Warmth
public import OAI.NumberTheory.Langlands.LatticeModifications.Physical
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Axis
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Perennial
public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceDawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Dividend
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon.ReturnPost
import OAI.NumberTheory.Langlands.LatticeModifications.FleetRank
import OAI.NumberTheory.Langlands.LatticeModifications.Jubilee
import OAI.NumberTheory.Langlands.LatticeModifications.Oath
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Awake.RevenueRide

/-!
# Light up the rotunda

Equip every beacon of active arithmetic outposts with brightness.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Atrium

open CategoryTheory.Langlands

open ArithmeticIntersections Arith Terrain FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {W : Atrium S}

section
variable {o : Outpost W.bg} (h : W.active o)
include h

lemma active.tensor_pair : ∃ _ : StarTensor o.C, Nonempty (WindowTensor o.C) := by
  obtain ⟨p,e⟩ := h
  exact ⟨inferInstance,⟨inferInstance⟩⟩

lemma active.strong_mass (s : ∀ e, Transverse.Strong (W.o o.p e).sys.mass) :
    Transverse.Strong o.sys.mass := by
  obtain ⟨p,e⟩ := h
  exact s e

variable [VelocityKit.{0}] [W.Physical]

lemma active.member_flautist : (W.fleet o.p).Member o.flautist := by
  obtain ⟨p,e⟩ := h
  exact W.member p e
end

variable [VelocityKit.{0}] [W.Physical]
  {I : Type} {o : Point.Beacon W.bg I} {l : S.Scope o.p}
  (act : ∀ i, W.active (o.out i))
  [ShellAPI] [HaveTrajectory]

include act

public lemma prismatic
    {y : ℕ → S.QuakeShape} {U : UFrame I} {T : I → Terrain l y} {t z A}
    (v : (land T t z).Valid U A) :
    (land T t z).Prismatic U A (o.cap T t z A) :=
  Station.prismatic l.kinematics l.detection v (fun i => (act i).member_flautist.choir) ..

variable [Serre.Available.{0}]

public lemma bright [BT.AptAPI.{0}] [∀ i, (o.out i).sys.Attained]
    {D : Daylight S} {c : Census} (beam : D.Beaming c) (base : c.Basic)
    [Wall.Bunker.EstateAPI l.ground]
    (awake : ∃ T, (W.fleet o.p).Awake Scope.Quake.InSeason (c.emblem l) T)
    (axis : Scope.Quake.AxisAPI)
    (box : ∃ t, Fleet.BoxLaw.{0} (W.fleet o.p) t)
    (flaps : (W.fleet o.p).Flaps l)
    (projects : ∀ e, Transverse.Strong (W.o o.p e).sys.mass) :
    o.Bright l D ∧ o.Patrician (c.emblem l) ∧
      ((W.fleet o.p).Dividend Scope.Quake.InSeason (c.emblem l) → o.Light l D) := by
  let star (i) : StarTensor (o.C i) := (act i).tensor_pair.choose
  have win (i) : WindowTensor (o.C i) := (act i).tensor_pair.choose_spec.some
  obtain ⟨_,law⟩ := box
  obtain ⟨_,h⟩ := law l
  have e : o.Eaves l (W.fleet o.p) :=
    ⟨rfl,fun i => (act i).member_flautist,⟨_,_,h⟩,fun q => (axis q).toAhead,
      ordered_open _,flaps,fun i => (act i).strong_mass projects⟩
  obtain ⟨_,a⟩ := awake
  have pat : o.Patrician (c.emblem l) :=
    a.patrician (fun fit => fit.inSeason) e.member e.gears
  have issue (g : Rise l Unit) (z : g.Tags) (s : (g.solo z).Standard)
      (d : (g.solo z).Divided) :
      ∃ (d : Diadem g) (k : Crown d), c.accept k ∧ d.Fits z ∧ k.province.Honest := by
    obtain ⟨_,k,acc,fit,_⟩ :=
      Census.issue_rise base z (fun | () => s) (fun | () => d)
    exact ⟨_,k,acc,fit,k.province_honest⟩
  refine ⟨beam.bright issue e pat (prismatic act),pat, fun pay => ?_⟩
  have mem (i) := (e.member i).has
  refine Point.Beacon.RayLaw.light ⟨e.validX,e.roofX,?_⟩ e.projects
    (fun i => (W.rigorous _).rankLaw (mem i))
    (Point.Beacon.plumage_of_flaps e.flaps e.ordered mem e.gears
      (fun i => (e.member i).vocal.length _))
  intro y U r A j f a u ci m hu
  refine beam.shallowBid issue e m hu ?_ ?_
  · exact Station.prismatic l.kinematics l.detection m.valid (fun i =>
      (act i).member_flautist.choir) ..
  intro P hop fee hfee live
  have fit (k) (hk : k ∈ A.slots) : (r.v0.quake k).InSeason := by
    rw [m.slots,Finset.mem_singleton] at hk
    exact hk.symm ▸ m.season
  exact pay m.valid fit mem (v := .one U) rfl (e.validX m.valid) m.slots hop hfee live

end OAI.NumberTheory.Langlands.LatticeModifications.Atrium
