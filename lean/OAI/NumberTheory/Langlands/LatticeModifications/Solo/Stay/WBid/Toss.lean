module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Spire
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stamp.Shares
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Wallet
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.Porthole.TagMetric
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.WireSys.OpBasic

/-!
# Stamp criterion for W

Unary on a Pearl. Given horizontal approval in a Wallet, the tossed high wage
passes Shares, i.e., passes the stamp test (as used in K) with respect to
the raw W equations as turned to the donor.
In fact an Era wage passes iff it's the vote of this toss.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.WBid
open ArithmeticIntersections Arith Supply Emission Stereo Cuisine Tide Pair.Illum Filter Stamp
open scoped Ac _root_.Topology
set_option autoImplicit false

private theorem normalize {I : Type} {U : Filter I} {u a : I → ℝ}
    (pos : ∀ i, 0 < u i) (h : Tendsto (fun i => a i * u i) U (𝓝 1))
    (cost : I → ℝ) :
    Tendsto (fun i => cost i / u i) U (𝓝 0) ↔
    Tendsto (fun i => cost i * a i) U (𝓝 0) := by
  constructor
  · intro g
    rw [← zero_mul (1 : ℝ)]
    refine (g.mul h).congr fun i => ?_
    have := pos i
    field_simp
  · intro g
    rw [← zero_div (1 : ℝ)]
    refine (g.div h one_ne_zero).congr' ?_
    filter_upwards [h.eventually (lt_mem_nhds zero_lt_one)] with i hi
    have := pos i
    have : a i ≠ 0 := left_ne_zero_of_mul (ne_of_gt hi)
    rw [Pi.div_apply]
    field_simp

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {W : Palace S} {P : Stay W}
  {I : Type} {U : UFrame I} {m : (P.seat.script.theme I).Records}
  {f : Face} {y : ℕ → S.QuakeShape} {t : Terrain P.l y}

/-- Price compatibility. Depends only on outpost, words, terrain and auxiliary,
not the horizontal level. -/
def Gauge (P : Stay W) (U : UFrame I)
    {y : ℕ → S.QuakeShape} (t : Terrain P.l y)
    (m : (P.seat.script.theme I).Records) (a : Buoy I W.bg.N.op) : Prop :=
  ∀ cost : I → ℝ,
  Tendsto (fun i => cost i / t.unit W.bg.gears (word P m a i)) U.f (𝓝 0) ↔
    Tendsto (fun i =>
      cost i * P.out.sys.op.mass (W.foundry.ribbon.v (word P m a i)) *
        P.out.sys.op.mass (a.aux i)) U.f (𝓝 0)

variable [Reamp.{0}]

def Close (t : Terrain P.l y) (U : UFrame I)
    {a : Buoy I W.bg.N.op} (x y : DomainLog P m a) : Prop :=
  Tendsto (fun i => dist (x ⟨i,()⟩) (y ⟨i,()⟩) /
    t.unit W.bg.gears (word P m a i)) U.f (𝓝 0)

theorem Gauge.close {a : Buoy I W.bg.N.op} (g : Gauge P U t m a)
    (x y : DomainLog P m a) :
    Close t U x y ↔ Like U (develop P m a x) (develop P m a y) := by
  refine (g _).trans (tendsto_congr' (.of_forall fun i => ?_))
  dsimp only [develop, film]
  erw [WireSys.dist_cyl, WireSys.dist_cyl, WireSys.dist_toOp]
  rfl

variable {o : P.seat.Opals} {q z : ℚ}

private theorem amplify (hw : (P.pulp t).Wallet U m f o q)
    (w : Pearl P.playing U m f) (cost : I → ℝ) :
    Tendsto (fun i => cost i / (m.station U f).unit w.mark i) U.f (𝓝 0) ↔
      Tendsto (fun i => cost i * W.foundry.rank (w.aux i)) U.f (𝓝 0) := by
  apply normalize (fun i => Scale.unit_pos ..)
  rw [w.marked]
  refine w.wave.mass.congr fun i => congrArg (· * _) ?_
  exact (PIT.weight_word (P.playing.press m) w.bag
    (fun j => (P.playing.years I j).wires (w.aux j)) i).trans
    (hw.capital.staffed.rank (w.aux i))

theorem gauge (w : Pearl P.playing U m f) (hw : (P.pulp t).Wallet U m f o q) :
    Gauge P U t m w.toBuoy := by
  intro cost
  refine (hw.currency w.valid.focal.toOrdMark cost).trans
    ((amplify hw w _).trans (tendsto_congr' (.of_forall fun i => ?_)))
  have e : P.out.sys.op.mass = W.foundry.rank :=
    (funext P.turn.op.mass_eq).symm.trans hw.capital.mass
  dsimp only
  rw [e, hw.capital.ready.calibration]

private theorem dist_toss (a : Buoy I W.bg.N.op)
    (c : KH.Capital P.seat.tailor W.shop)
    (p : Stamp.Rank P m a) (i : I) :
    let s := (Stamp.radio P m a i).shot
    let v : Sb (s.load s.coin) := KH.voucher P.seat.tailor () W.foundry (word P m a i) (p i)
    ∀ k, dist (s.port.tag (s.feed.pull (s.toss k))) (Stamp.image P m a p i)
      = dist (s.barrel.pull k) v * W.foundry.rank (a.aux i) := by
  intro s v k
  rw [s.feed_pull_toss]
  have e : Stamp.image P m a p i = s.port.sys.ten.cyl s.X (s.port.tag v) :=
    P.seat.dress.direct.base.app_cyl (a.aux i) _
  rw [e]
  change dist (s.port.sys.ten.cyl s.X (s.port.tag (s.barrel.pull k))) _ = _
  rw [WireSys.dist_cyl, Porthole.dist_tag, s.w, div_one, s.mass c.staffed]
  rfl

abbrev raw (w : Pearl P.playing U m f) (o : P.seat.Opals) (z : ℚ) :
    Stamp.Rank P m w.toBuoy :=
  fun i => o z (word P m w.toBuoy i)

abbrev toss (w : Pearl P.playing U m f) (o : P.seat.Opals) (q z : ℚ) :
    (Stamp.radio P m w.toBuoy).Domain :=
  fun i => (Stamp.radio P m w.toBuoy i).shot.toss
    ((((P.seat.lights o I).duo f q m).hi z).cut i (w.bag i))

theorem shares_toss (w : Pearl P.playing U m f)
    (hw : (P.pulp t).Wallet U m f o q) (l : XP.Live f q w.fare z) :
    Stamp.Shares P U m w.toBuoy
      (Stamp.neg P m w.toBuoy (toss (P := P) w o q z))
      (fun i => P.turn (o z (Stamp.word P m w.toBuoy i.1))) := by
  apply (shares_image _ (raw (P := P) w o z)).mpr
  have h := hw.debt w.valid.focal.toOrdMark l
  refine ((amplify hw w _).mp h).congr fun i => ?_
  exact (dist_toss w.toBuoy hw.capital (raw (P := P) w o z) i _).symm

variable [Serre.Available.{0}]

theorem vote_iff (w : Pearl P.playing U m f)
    (hw : (P.pulp t).Wallet U m f o q)
    (x y : (Stamp.radio P m w.toBuoy).Domain) :
    let r := (Stamp.radio P m w.toBuoy).table U
    Like U (Stamp.neg P m w.toBuoy x) (Stamp.neg P m w.toBuoy y) ↔
      r.vote x = r.vote y := by
  intro r
  have l : Tendsto
      (fun i => dist (Stamp.neg P m w.toBuoy x i) (Stamp.neg P m w.toBuoy y i))
      U.f (𝓝 (dist (r.vote x) (r.vote y))) := by
    refine (r.resonance w.valid.holds x y).congr' ?_
    have a := w.valid.focal
    filter_upwards [hw.sound, a.allowed.valid, a.plain] with i h u p
    let s := (Stamp.radio P m w.toBuoy i).shot
    have e := s.feed_epic (hw.capital.validate () h u p).1
    erw [Stamp.neg, Stamp.neg, Porthole.dist_tag, Shot.w, div_one]
    change dist (x i) (y i) = dist (s.feed.pull _) (s.feed.pull _)
    exact le_antisymm (by
      have g := s.feed.dist_push_le (s.feed.pull (x i)) (s.feed.pull (y i))
      rwa [e.push_pull, e.push_pull] at g) (Mor.dist_pull_le ..)
  constructor
  · exact fun h => dist_eq_zero.mp (tendsto_nhds_unique l h)
  · intro e
    rw [e, dist_self] at l
    exact l

/-- Full characterization after approval.
For a test against raw equations `p` agreeing with turned opal:
passing iff vote equals tossed wage.
Thus independent even of the year representative used in `vote`. -/
theorem shares_iff (w : Pearl P.playing U m f)
    (hw : (P.pulp t).Wallet U m f o q) (l : XP.Live f q w.fare z)
    (x : (Stamp.radio P m w.toBuoy).Domain)
    (p : DomainLog P m w.toBuoy)
    (h : Close t U p (convertRank P m w.toBuoy (raw (P := P) w o z))) :
    let r := (Stamp.radio P m w.toBuoy).table U
    Stamp.Shares P U m w.toBuoy (Stamp.neg P m w.toBuoy x) p ↔
      r.vote x = r.vote (toss (P := P) w o q z) := by
  let k := raw (P := P) w o z
  have e := ((gauge w hw).close _ _).mp h
  have y := (shares_image _ k).mp (shares_toss w hw l)
  exact (Iff.trans ⟨fun s => s.congr e, fun s => s.congr e.symm⟩
     (shares_image _ k)).trans
    (Iff.trans ⟨fun g => g.trans y.symm, fun g => g.trans y⟩
      (vote_iff w hw _ _))

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.WBid
