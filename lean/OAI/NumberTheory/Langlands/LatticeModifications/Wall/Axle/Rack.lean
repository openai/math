module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Binder

/-!
# Supply of acceptable tests and conclusion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

set_option autoImplicit false

open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}


variable {D : Setting R} {a : Axle D S} {b : a.Float} {Z : Screen D S}
variable {L : ℕ} {T : Trait S} {Y : Space R.k}

variable [GreenLaw R.k] [ChartDimAPI R.k] [IrisLaw R]

open VHeight

lemma emptyRack {n} (rx : Roof Z.space n) (y : Z.space R.home)
    (empty : spot (Z.base.app y) ∉ a.b.shade Z.level) :
    ∃ s : Slip b Z T L, QFTap s.f (spot y) := by
  let u := ptMap Z.base ⁻¹' (a.b.shade Z.level)ᶜ
  let V := Z.space.onSet u
  have op : IsOpen u :=
    (closed_shade _ _).isOpen_compl.preimage (continuous_ptMap _)
  have ok : Accept b L (0 : VHeight ((Z.param T).over V.ι)) := by
    intro F C t N s g x hx p w now f
    apply Eq.symm
    apply f.off w
    change spot (Z.base.app (Z.space.map F.red x.1)) ∉ _
    have mem := spot_mem.mp (V.space.map F.red x).2
    unfold u at mem
    rw [Set.mem_preimage,spot_map] at mem
    exact mem
  have mem : spot y ∈ u := by unfold u; rwa [Set.mem_preimage,spot_map]
  exact ⟨⟨_,_,rx.chart.openImm (openImm_onSet op),_, GreenLaw.zero _,le_rfl,ok⟩,
    throughOpen op mem rx⟩

variable [CabinLaw S] [WingIsolation R]

lemma rackBundle [NeZero Z.level] (LAND : Painted (land S))
    (PAIR : Painted (runway S Z.level)) (good : a.Good) (ready : b.Ready)
    (setup : SetUp a Z L) (ab : Abundant S Z.level)
    {n} (roofs : Aisle b Z n)
    (hair : Hair a.b a.draw Z.level) (wk : Whisk b Z T) :
    Bundle b Z T L := by
  intro y t
  by_cases sh : spot (Z.base.app y) ∈ a.b.shade Z.level
  · have LAYER := (IrisLaw.eyes roofs.x.chart).toPainted
    obtain ⟨d,p,hp,u⟩ := wk.attend LAND PAIR LAYER ready hair ab t sh
    have r := roofs.y.openImm p.op
    refine ⟨⟨_,p.f,r.chart,p.charge d,?_,?_,hp.charged LAND good ready setup⟩,
      tap roofs.x r u⟩
    · unfold Tapper.charge
      split
      · exact green_sip r.chart good T p.f _
      · exact GreenLaw.zero _
    · unfold Tapper.charge
      split
      · exact fun _ _ => good.nonneg _ _
      · exact le_rfl
  · exact emptyRack roofs.x y sh

variable [AnchorAPI R.k] [RoofLaw R.toGround]
  [TapAPI R.k] [TapLiftAPI R.k] [FlightLaw S]

open Filter

lemma bookOnRack
    (whisk : ∀ {D : Setting R} {a : Axle D S} (b : a.Float) (Z : Screen D S)
      [NeZero Z.level] (T : Trait S), Whisk b Z T) :
    BookLaw S where
  produce {D a b} good ready := by
    refine ((good.isolated.hair good.zero).and (eventually_gt_atTop 0)).mono ?_
    rintro _ ⟨hair,pos⟩ ab Z rfl v L setup T seen
    have : NeZero Z.level := ⟨pos.ne'⟩
    obtain ⟨_,r⟩ := aisle_roof ready v
    obtain ⟨_,s⟩ := side_roof S Z.level
    obtain ⟨_,u⟩ := RoofLaw.meadow (G := R.toGround) S.Rung
    have LAND := (IrisLaw.eyes (R := R) u.chart).toPainted
    have bun := rackBundle LAND (IrisLaw.eyes s.y.chart).toPainted good ready setup ab r hair
      (whisk b Z T)
    obtain ⟨h,p,green,nn⟩ := bun.fasten r.x setup ab seen
    exact ⟨h,p.receipt r.x.chart LAND (IrisLaw.eyes r.x.chart).toPainted r.y.chart good
      setup ab seen green nn⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
