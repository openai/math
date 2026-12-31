module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.WBid.Toss
public import OAI.NumberTheory.Langlands.LatticeModifications.Anther.Walk
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued.PassiveSticker
import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress.Sew
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.WireSys.Emb.Deamp
import OAI.NumberTheory.Langlands.WireSys.OpBasic
import OAI.NumberTheory.Langlands.RankPP.RankLip

/-!
# Accrual in active measurement suffices for level proximity

For W: accepting bids in the very Era gauges used to measure W criterion.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.WBid

open ArithmeticIntersections Arith Supply Stereo Cuisine Tide Pair.Illum Filter Stamp
open scoped Ac _root_.Topology
set_option autoImplicit false

section
variable {C : Ac} [Tensor C] {S T : WireSys C} [S.Attained] (f : S.Emb T)
    {X : C} (Y Z B : C)

private theorem triple_base
    (x : T.pred X) (b : S.pred (B ⊗ₒ ((X ⊗ₒ Y) ⊗ₒ Z))) :
    ∃ p : S.pred X, dist (f p) x * T.mass Y * T.mass Z * T.mass B ≤
      dist (f b) (T.ten.lcyl B (T.ten.cyl Z (T.ten.cyl Y x))) := by
  let v := T.ten.cyl Z (T.ten.cyl Y x)
  obtain ⟨p, hp⟩ := f.closest_cyl x
  obtain ⟨q, hq⟩ := f.closest_cyl (T.ten.cyl Y x)
  obtain ⟨r, hr⟩ := f.closest_cyl v
  use p
  apply (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (hp q) (T.mass_nonneg _)).trans (hq r))
    (T.mass_nonneg B)).trans
  let i := tBraid ((X ⊗ₒ Y) ⊗ₒ Z) B
  apply (hr (S.map i.inv b)).trans
  have h := T.dist_map i.inv (f b) (T.map i.hom (T.ten.cyl B v))
  rwa [← f.app_map, T.map_inv_hom] at h

private theorem triple (x : T.pred X)
    (b : S.op.pred (B.op ⊗ₒ ((X.op ⊗ₒ Y.op) ⊗ₒ Z.op))) :
    ∃ p : S.pred X,
      dist (f p) x * T.op.mass Y.op * T.op.mass Z.op * T.op.mass B.op ≤
      dist (f.op b)
        (T.op.ten.lcyl B.op (T.op.ten.cyl Z.op (T.op.ten.cyl Y.op (T.toOp _ x)))) := by
  obtain ⟨b, rfl⟩ := (S.toOp (B ⊗ₒ ((X ⊗ₒ Y) ⊗ₒ Z))).surjective b
  obtain ⟨p, h⟩ := triple_base f Y Z B x b
  refine ⟨p, ?_⟩
  erw [T.mass_op, T.mass_op, T.mass_op, ← T.toOp_cyl, ← T.toOp_cyl,
    ← T.toOp_lcyl, f.op_apply, T.dist_toOp]
  exact h

end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {W : Palace S} {P : Stay W}
  {I : Type} {U : UFrame I} {m : (P.seat.script.theme I).Records}
  {y : ℕ → S.QuakeShape} {t : Terrain P.l y}
  {a : Buoy I W.bg.N.op}
  [Reamp.{0}] [P.seat.sys.Attained]

/-- Even such active comparison earns raw comparison. -/
public theorem deamp (g : Gauge P U t m a)
    {r : DomainLog P m a} {f : Bank P m a}
    (s : Shares P U m a f r) :
    ∃ p : Stamp.Rank P m a, Close t U (convertRank P m a p) r := by
  obtain ⟨cs, b, -, s⟩ := shares_def.mp s
  let X := P.out.sys.op
  let Y i := W.foundry.ribbon.v (word P m a i)
  let Z i := a.aux i
  let B i := W.M.bat (cs i)
  have h (i : I) :
      ∃ p : W.bg.Cuts S P.seat.sys (word P m a i),
        dist (P.turn p) (r ⟨i,()⟩) * X.mass (Y i) * X.mass (Z i) ≤
        dist (P.turn.op (b i)) (explicitImage cs r i) := by
    have e : P.out.sys.op.mass (B i).unop.op = 1 :=
      (P.turn.op.mass_eq _).symm.trans (P.seat.dress.direct.small _)
    obtain ⟨p, hp⟩ := triple P.turn (Y i).unop (Z i).unop (B i).unop (r ⟨i,()⟩) (b i)
    rw [e, mul_one] at hp
    exact ⟨p, hp⟩
  choose p hp using h
  refine ⟨p, (g _).mpr (squeeze_zero (fun i => ?_) hp s)⟩
  exact mul_nonneg (mul_nonneg dist_nonneg (X.mass_nonneg _)) (X.mass_nonneg _)

public theorem near (g : Gauge P U t m a)
    {r : DomainLog P m a} {f : Bank P m a}
    (s : Shares P U m a f r) :
    Anther.Near U t P.turn (fun i => r ⟨i,()⟩) := by
  obtain ⟨p, h⟩ := deamp g s
  intro ε pos
  exact (h.eventually (gt_mem_nhds pos)).mono fun i e => ⟨p i, e⟩

public theorem transferable (g : Gauge P U t m a)
    {r : DomainLog P m a} {f f' : Bank P m a}
    (s : Shares P U m a f r) (e : Like U f f') :
    Shares P U m a f' r := by
  obtain ⟨p, h⟩ := deamp g s
  have l := (g.close _ _).mp h
  have i := (shares_image _ p).mp (s.congr l.symm)
  exact ((shares_image _ p).mpr (e.symm.trans i)).congr l

/-- Even on **every** resolution through batteries, passing Shares means
agreement of the amplified measurements (in Era rank precision). -/
public theorem shares_iff_resolved (g : Gauge P U t m a)
    {f : Bank P m a} {cs} {b : Stamp.Storage P m a cs} (c : Closes b f)
    (r : DomainLog P m a) :
    Shares P U m a f r ↔ Witness U b r := by
  constructor
  · intro s
    obtain ⟨p, h⟩ := deamp g s
    have l := (g.close _ _).mp h
    have i := (shares_image _ p).mp (s.congr l.symm)
    exact ((witness_image c p).mpr i).trans (explicit_like.mpr l)
  · exact fun h => shares_def.mpr ⟨_, b, c, h⟩

variable {o : P.seat.Opals} {q : ℚ} {k : Face}

omit [P.seat.sys.Attained] in
/-- Issuance on the bidding wire: quotient by amplified plan negative.
Here with any Wallet (e.g. at a different plaque, for bidding
before approval). -/
public theorem issuance [Lander.PrintedKit] (w : Pearl P.playing U m k)
    (hw : (P.pulp t).Wallet U m k o q) :
    let a := w.toBuoy
    let p := Issued.ordinary P m a
    ∀ᶠ i in U.f,
      let s := (Stamp.radio P m a i).shot
      let v := Issued.issue P m a i
      v.Epic ∧ v.ker = (Issued.model P).cut (tape P m a p i) ∧
      s.feed = P.seat.dress.console.w.F.map v ∧
      s.feed.Epic ∧ s.port.tag s.feed.ker = image P m a p i := by
  intro a p
  have d := w.valid.focal
  filter_upwards [hw.sound, d.allowed.valid, d.plain] with i e u l
  intro s v
  obtain ⟨epi, ker⟩ := Issued.quotient P m a i (hw.capital.key.quotes e) u l
  have ex := P.seat.dress.console.scales.exact
  refine ⟨epi, ker, rfl, ex.map_epic epi, ?_⟩
  refine (ex.sub_ker v).symm.trans ?_
  refine (congrArg P.seat.dress.console.w.F.sub ker).trans ?_
  exact (P.seat.dress.special_sub _).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.WBid
