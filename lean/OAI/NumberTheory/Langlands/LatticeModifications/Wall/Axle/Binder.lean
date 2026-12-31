module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Paid.Receipt

/-!
# Gluing all acceptable tests
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

set_option autoImplicit false

open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}


variable {D : Setting R} {a : Axle D S} {b : a.Float} {Z : Screen D S}
variable {L : ℕ} {T : Trait S} {Y : Space R.k}

open VHeight

structure Slip (b : a.Float) (Z : Screen D S) (T : Trait S) (L : ℕ) where
  Y : Space R.k
  f : Y ⟶ Z.space
  chart : Charted Y
  price : VHeight ((Z.param T).over f)
  green : price.Verdant
  nn : 0 ≤ price
  ok : Accept b L price

variable [GreenLaw R.k] [AnchorAPI R.k] [ChartDimAPI R.k]
  [NeZero Z.level] [CabinLaw S] [FlightLaw S]

lemma slip_compat (cz : Charted Z.space) (setup : SetUp a Z L)
    (ab : Abundant S Z.level) (seen : Seen b T L) :
    VHeight.Compatible (f := fun s : Slip b Z T L => s.f) Slip.price := by
  obtain ⟨F,C,g,s,t,N,w⟩ := seen
  intro i j A x y e hx hy
  have ct := i.chart.pb j.chart cz i.f j.f
  have away : (((Z.param T).over i.f).over (pb.fst _ _)).Away
      ((Z.param T).over j.f) (pb.snd i.f j.f) := by
    intro B z hz
    change IsUnit ((Z.param T).val (j.f.app z.1.2))
    rw [← z.2]
    exact hz
  refine scope_eq ct (green_over ct i.green (pb.fst _ _)) (GreenLaw.pull j.green ct away)
    w.ne w.small isClosed_univ.isLocallyClosed ?_ A ⟨(x,y),e⟩ hx trivial
  intro z hz now _
  change (Z.param T).val (i.f.app z.1.1) = _ at now
  obtain ⟨p,f⟩ := fare_exists (a := a) (g := g) (s := s) setup.high ab w.small
    (x := i.f.app z.1.1) now
  refine (i.ok _ _ w now f).trans (Eq.symm ?_)
  erw [z.2] at now f
  exact j.ok _ _ w now f

def Bundle (b : a.Float) (Z : Screen D S) (T : Trait S) (L : ℕ) : Prop :=
  ∀ y : Z.space R.home, Z.t.app y = (0 : R.Coord _) →
    ∃ s : Slip b Z T L, QFTap s.f (spot y)

variable [IrisLaw R]

lemma Bundle.fasten [TapAPI R.k] [TapLiftAPI R.k]
    {n} (rx : Roof Z.space n) (setup : SetUp a Z L)
    (ab : Abundant S Z.level) (seen : Seen b T L)
    (bun : Bundle b Z T L) :
    ∃ h : VHeight (Z.param T), Paid b L h ∧ h.Verdant ∧ 0 ≤ h := by
  have family : Taps (Z.param T) (fun i : Slip b Z T L => i.f) := by
    intro x zero cl
    obtain ⟨y,rfl⟩ := (IrisLaw.eyes rx.chart).fills x cl
    rw [spot_point] at zero
    apply bun
    apply (ConcreteCategory.bijective_of_isIso (core.proj R.p R.home)).1
    rw [_root_.map_zero]
    exact ((Z.param T).sec.zeroSet_field (K := R.k) y).mp zero
  obtain ⟨h,⟨green,read⟩,-⟩ := family.glue_verdant rx.chart rx.normal Slip.price Slip.green
    (slip_compat rx.chart setup ab seen)
  have good {F : FieldOver R.toGround} {t : unitBall F.K} (ht : ‖t‖ < 1)
      (x : Z.space F.ring) (hx) (now : (Z.param T).val x = (t : F.ring)) :
      ∃ (i : Slip b Z T L), ∃ y hy, i.f.app y = x ∧
        h F.naturalEnv ⟨x,hx⟩ = i.price F.naturalEnv ⟨y,hy⟩ := by
    obtain ⟨i,q⟩ := bun (Z.space.map F.red x) ((Z.t.naturality ..).trans (red_time ht _ now))
    obtain ⟨y,rfl⟩ := liftTap rx q
    exact ⟨i,y,hx,rfl,by rw [← read i]; rfl⟩
  refine ⟨h,?_,green,?_⟩
  · intro F C t N s g x hx p w now f
    obtain ⟨i,y,_,rfl,e⟩ := good w.small x hx now
    exact e.trans (i.ok _ _ w now f)
  · obtain ⟨F,_,_,_,t,_,w⟩ := seen
    have := ac F
    apply Verdant.anchor_le rx.chart F.naturalEnv t w.ne (positive w.ne w.small)
      (GreenLaw.zero _) green
    intro x hx now
    obtain ⟨i,y,_,_,e⟩ := good w.small x hx now
    rw [e]
    exact i.nn _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
