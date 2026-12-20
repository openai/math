/- Changed for OAI.NumberTheory.EllipticRank (sparse).
Ready.spectator restricted to Full for OAI.NumberTheory.EllipticRank. -/
module
public import OAI.NumberTheory.RankCircuits.VF.Forge.Proxy
public import OAI.NumberTheory.RankCircuits.VF.Forge.Temperatures

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


variable {z : Archive} {s : Slot}
variable [PlaceAPI]
variable {X X' : Wind z} {Y Y' : Snow z s}

theorem outlook_round (x : X.box amplitude) (y : Y.box amplitude)
    (p : (wheel z).Pick) :
    outlook z s (X.round p) Y =ₐ[z.main.G.res mist.v] outlook z s X Y := by
  have h := ((wheel_hazy (x.map (fall z s)) p).weaken mist_gust.le)
  have k := (Flag.Hazy.refl _).ndsq h ((y.fits mist_cap).map (rise z s))
    ((x.fits mist_cap).map (fall z s)) (mist_G z)
  simp only [outlook,CutMap.map_round]
  unfold rise fall at k
  trop +ring -triggers only [k]

theorem outlook_cool (x : X.box amplitude) (y : Y.box amplitude)
    (h : ((rise z s).map Y).Hazy mist ((rise z s).map Y'))
    (cheap : lowCost z s Y' ≤ lowCost z s Y) :
    outlook z s X Y' ≤ₐ[z.main.G.res mist.v] outlook z s X Y := by
  have k := h.ndsq (Flag.Hazy.refl _) ((y.fits mist_cap).map (rise z s))
    ((x.fits mist_cap).map (fall z s)) (mist_G z)
  unfold rise fall at k
  unfold outlook
  trop +ring -triggers only [k,cheap]

theorem cool_low (g : Grain z.main.G) (l : Low s) (y : Y.Within g.lo g.hi) :
    ∃ p : g.Pick, lowCost z s (Y.round p) ≤ lowCost z s Y := by
  let r := z.lReg l
  obtain ⟨p,hp⟩ := g.exists_pick_cut Y r.expense
  use p
  change r.charge (Y.round p) ≤ r.charge Y
  rw [r.charge_eq,r.charge_eq]
  exact y.round_lift_le p r.expense hp

/-- Input high target, ready and on sweep mesh. -/
structure Sleet (X : Wind z) : Prop extends Ready z X where
  grid : X.On (wheel z)

theorem cool_high (x : Ready z X) (p : (wheel z).Pick)
    (m : p.Minimizes fun t => (z.hReg low0_low).expense (X.cut t)) :
    highCost z (X.round p) ≤ highCost z X ∧ Sleet (X.round p) := by
  have h : highCost z (X.round p) ≤ highCost z X := by
    let r := z.hReg low0_low
    change r.charge _ ≤ r.charge _
    rw [r.charge_eq,r.charge_eq]
    exact (box_wheel x.box).round_lift_le p _ m
  refine ⟨h, {
    box := wheel_box (X.round_on p)
    height := h.trans x.height
    spectator := fun P o w full => (wheel_hazy x.box p).leak ?_ (x.spectator P o w full)
    grid := X.round_on p }⟩
  rw [(z.poolCross low0_low).high_unit]
  rtrop only

theorem cool_produced (x : Ready z X) {p : (wheel z).Pick}
    (h : highCost z (X.round p) ≤ highCost z X)
    {o : Output z} (d : Produced (X.round p) o) :
    Produced X o where
  toDawn := d.toDawn
  height w := (d.height w).trans (AlmostLE.of_le h)
  forecast {s} l := by
    obtain ⟨F,f⟩ := d.forecast l
    refine ⟨F, { f with optimal := ?_ }⟩
    intro T t
    trop -triggers only [outlook_round x.box (dial_box f.onDial) p,
      outlook_round x.box t p,f.optimal T t]

theorem producer_of_sleet
    (run : ∀ (z : Archive) {I : NSA.Obj.{0}} [Testable I] (X : I → Wind z), Legal X →
      ∃ o : I → Output z, Legal o ∧ ∀ i, Sleet (X i) → Produced (X i) (o i)) :
    Producer := by
  constructor
  intro z I _ X L
  obtain ⟨r,_,g⟩ := Flag.grains L
  obtain ⟨p,lp,cheap⟩ := Grain.choose_pick (fun _ => wheel z)
    (fun i t => (z.hReg low0_low).expense ((X i).cut t))
    (fun i => wheel z ∪ r i) (fun _ => Grain.subset_union_left) (fun i t _ ht =>
      congrArg _ (((g i).mono Grain.subset_union_right).ceil ht))
  obtain ⟨o,lo,d⟩ := run z (fun i => (X i).round (p i)) (by legal)
  refine ⟨o,lo, fun i x => ?_⟩
  obtain ⟨h,s⟩ := cool_high x _ (cheap i)
  exact cool_produced x h (d i s)

end OAI.NumberTheory.RankCircuits.VF.Forge
