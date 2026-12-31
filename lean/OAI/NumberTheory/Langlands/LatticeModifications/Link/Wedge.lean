module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.RadioPost
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch.Guest
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Apron
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Portico
public import OAI.NumberTheory.Langlands.LatticeModifications.PointDawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AxlePlumb
public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Menu.Seasoned
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Peel

@[expose] public noncomputable section

/-!
## Bib

Plaque apron as platform for radio broadcasting.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open Tags.String MGL Wall Scene MulOpposite Triangle _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}

abbrev Both := Bool × Unit

abbrev Button (l : S.Scope p) := Spring (G:=l.ground) l.field

namespace Patch

open Topology.Langlands

abbrev Fit.Bud {L : Patch l} (h : L.Fit) :=
  Wall.Badge h.shape (l.roster Unit).home

variable {L : Patch l} {h : L.Fit}

abbrev note (b : h.Bud) : l.RootDay L.q.shape :=
  b.coast.radio l.field ()

/-- Small level virtually fixes a neighborhood of a broadcast string. -/
def Soundproof (h : L.Fit) : Prop :=
  ∀ (b : h.Bud), ∀ d > 0, ∀ w > 0, ∃ N : Subgroup l.J,
    IsCO N ∧ ∀ y, Synch d (note b) y → ∀ j ∈ N, Synch w y (l.dayShift j y)

abbrev mic (b : h.Bud) : Subgroup l.J :=
  l.ground.radioStab (b.coast ())

abbrev Twin (h : L.Fit) := residual h.shape.duo l.field

local notation "D" => (AutoSpace S.n F)


def correct (j : Both → l.J) (d : Both → D) :=
  letI := (l.setting Both).action
  op j⁻¹ • d

set_option backward.isDefEq.respectTransparency.types false in
structure Bib (b : h.Bud) (s : Button l) (r : ℝ)
    (G : Set D) (Ω : Anchor.Plaque S) (η : ℝ) where
  N : Subgroup l.J
  C : Set D
  band : l.Apron (mic b) N C Ω η
  co : IsCO N
  sub : N ≤ mic b
  fit : C ⊆ G
  hush : Hush (target b).coast {j | ∀ i, j i ∈ N} s r

attribute [local instance_reducible] Roster.duo

namespace Bib


variable {b : h.Bud} {s : Button l} {r} {G : Set (AutoSpace S.n F)}
    {Ω η} (q : Bib b s r G Ω η)

lemma air [PlumbAxleLaw h.shape] : OnAir b (L:=l.setting Both) q.band.A s r := by
  refine ⟨q.band.clopen, isolated b (fun _ _ _ => b.peel_shade _), ?_⟩
  rintro y close j ⟨stab,d,mem,mem'⟩
  exact q.hush y close j fun i => inv_mem_iff.mp
    (q.band.sep _ (show j⁻¹ ∈ (target b).coast.stab from inv_mem stab) d mem mem' i)

/-- Correcting from Stone pinning to blurred offset condition,
without changing string readings through the needed depth. -/
lemma aligned [HaveLocale]
    {x y : (Twin h).Strings} {d : Both → D}
    (root : InTune (r*s.v) y ((target b).coast.radio l.field))
    (j : (l.roster Unit).duo.JAll)
    (near : InTune s.through (j • x) y)
    (win : op j⁻¹ • l.ballot Both d ∈ q.band.A) :
    ∃ k : (l.roster Unit).duo.JAll, InTune s.through (k • x) y ∧
      correct k d (false,()) ∈ G ∧
      ∃ g ∈ Ω, l.geometry.Blur (correct k d (true,()))
        (l.geometry.shift (correct k d (false,())) g) := by
  let := l.action
  let := (l.setting Both).action
  have e : l.ballot Both (op j⁻¹ • d) = op j⁻¹ • l.ballot Both d :=
    (l.setting Both).plaques.diagram_smul ..
  obtain ⟨-,k,hk,g,hg,mem,blur⟩ := q.band.align _ (e.symm ▸ win)
  refine ⟨k⁻¹ * j,?_,?_⟩
  · rw [mul_smul]
    exact (near.smul _).trans (q.hush _ root _ (fun i => inv_mem (hk i))).symm
  · unfold correct
    rw [mul_inv_rev, inv_inv, op_mul, mul_smul]
    exact ⟨q.fit (mem _),g,hg,l.geometry_OK.blur_equivalence.symm blur⟩

end Bib

lemma seats {A : Type} [Finite A]
    (sound : Soundproof h) (apron : l.ApronWide)
    (B : A → h.Bud) (co : ∀ i, IsCO (mic (B i)))
    {η : ℝ} (small : η < 1) (g : Offset S.n F) :
    ∃ G : Set D, IsCompact G ∧ ∃ V ∈ 𝓝 g,
      ∀ Ω : Anchor.Plaque S, (Ω : Set (Offset S.n F)) ⊆ V →
        ∀ i s r, 0 < r → Nonempty (Bib (B i) s r G Ω η) := by
  choose C compact give using fun i =>
    apron _ (co i) _ small {g} isCompact_singleton
  choose V around give using fun i => give i g rfl
  refine ⟨⋃ i, C i, isCompact_iUnion compact, ⋂ i, V i, Filter.iInter_mem.mpr around, ?_⟩
  intro Ω sub i s r pos
  obtain ⟨N,cn,hn⟩ := sound (B i) _ (mul_pos pos s.pos) _ s.through_pos
  obtain ⟨band⟩ := give i Ω (sub.trans (Set.iInter_subset _ i)) _
    ((co i).inf cn) inf_le_left
  refine ⟨⟨_,_,band,(co i).inf cn,inf_le_left,Set.subset_iUnion _ i,?_⟩⟩
  exact fun y close j lev k => (hn (y k) (close.symm k).link _ (lev k).2).box

end Patch
end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Wedge — Wedge for the kettle

Transfer of wax and banquet onto buffet and servings.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open Wall AG Space _root_.CategoryTheory Kettle Canteen Insertion Scene

private lemma tipped {T : Tip ℝ} {κ} (g : T.Good κ) {x} (pos : 0 < x) :
    (T.map (x*·)).Good (x*κ) := by
  constructor <;> dsimp [Tip.map]
  · exact mul_le_mul_of_nonneg_left g.shallow_le pos.le
  · rw [← mul_sub]; exact mul_le_mul_of_nonneg_left g.shallow_high pos.le
  · exact mul_le_mul_of_nonneg_left g.deep_le pos.le
  · rw [← mul_sub,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left g.deep_high pos.le
  · rw [← mul_sub]
    exact fun h => mul_le_mul_of_nonneg_left (g.safety ((mul_lt_mul_iff_right₀ pos).mp h)) pos.le

variable {R : Roster} {S : Shape R}
    {O : Layer S} {f : Fan S} {w : f.Wrap} {h : (1:ℕ∞) ≤ O.level}
    {J C I : Type}
    [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C] [Nonempty C]
    {D : Dialect J C S.Panel I}

local notation "K" => Knot J C D.d

def channel : Snack (Knot J C D.d) → D.Track
  | none => none
  | some (k,.apex) => some (k,none)
  | some (k,.shallow) => some (k,some false)
  | some (k,.deep) => some (k,some true)

variable [LinearOrder I]

namespace Banquet

def buffet (m : Banquet w h D) (p : S.Panel → ℝ) (u : ℝ) : Menu w h K where
  X := m.X
  down := m.down
  ticket := m.ticket
  p := p
  g := D.slope f.speed none
  j := D.j
  factor := D.d * D.σ
  κ := u * D.κ

end Banquet

def Planted {A : Type}
    (m : Bean (w.sailModel O h).farm.param.Touch (Option S.Panel) I)
    (b : A → Wall.Badge S R.home) : Prop :=
  ∀ z n, m.F.dim n = 0 → 0 < m.reach z n →
    ∃ i, z.A.center (((w.sailModel O h).map ≫ O.base).app z.x) ∈ (b i).canopy O.level

lemma Banquet.Ready.buffet_prepared
    {A : Type} {b : A → Wall.Badge S R.home}
    {m : Banquet w h D} {p} {bean} {P u}
    (ready : m.Ready p bean u) (clean : D.Clean bean P u)
    (planted : Planted bean b) (dim : D.d = S.dim + S.dim) :
    (m.buffet p u).Prepared b := by
  refine ⟨ready.noble,fun k => ⟨ready.eff k,ready.money k,?_⟩,ready.weak,ready.bill,?_,
    fun c e d => ready.pay c e (d.trans dim.symm),ready.safe⟩
  · intro z hz
    obtain ⟨n,low,near⟩ := ready.reach k z hz
    obtain ⟨i,s⟩ := planted _ _ low near
    refine ⟨i,?_⟩
    change z.A.center ((m.X.map ≫ O.base).app z.x) ∈ _
    rw [← m.sail.over]
    exact s
  · intro i
    obtain ⟨a,cash⟩ :=
      ((Till.Cash.nat D.d).mul clean.cash.σ).mul (clean.cash.slope f none i)
    exact ⟨a,Rat.cast_nonneg.mp
      ((mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        clean.small_.sigma.le) (D.slope_pos _ _ _ (fan_pos ..)).le).trans_eq cash.symm),cash⟩

variable [IsIso O.forget]
    {F : FieldOver R.toGround} {L : Setting R.duo}

attribute [local instance_reducible] Roster.duo

namespace Wax

def prices (v : Wax w h D) (s : Spring F)
    (b : Wall.Badge S R.home) (W : Set L.Stone) (g r : ℝ)
    (x : (residual S.duo F).Strings) (d : L.Stone) (k : Snack K) :=
  v.ticket s b W g r x d (channel k)

variable {v : Wax w h D} {s : Spring F} {b : Wall.Badge S R.home} {W : Set L.Stone} {g r : ℝ}
    {x : (residual S.duo F).Strings} {d : L.Stone}

namespace Receipt

variable (c : v.Receipt s b W g r x d)
local notation "prices'" => v.prices s b W g r x d

omit [LinearOrder I] in
lemma top : prices' none = (s.v*v.u)*(c.say.sounds D).price := c.price none

omit [LinearOrder I] in
lemma charges (k) :
    tip prices' k = (c.say.tip D k).map ((s.v*v.u)*·) :=
  congr (congrArg₂ Tip.mk (c.price _) (c.price _)) (c.price _)

omit [LinearOrder I] in
lemma active {k} (n : ¬ (tip prices' k).Flat) :
    ¬(c.say.tip D k).Flat := by
  rw [c.charges] at n
  exact fun h => n ⟨congrArg _ h.1,congrArg _ h.2⟩

variable (a : v.Approved s b W g r)
include c a

lemma sweet [Nonempty J] [Fintype I] [Nonempty I] :
    Sweet (s.v*(v.u*D.κ)) prices' where
  good k := by
    rw [c.charges,← mul_assoc]
    exact tipped (c.say.tip_good a.fit k) (mul_pos s.pos a.threshold.upos)
  excl n n' := (c.lit a (c.active n)).uniq (c.active n) (c.active n')

lemma paid {money H} (enough : D.d*g ≤ money) (limit : (s.v*v.u)*(D.d*g) ≤ H) (k) :
    (tip prices' k).apex ≤ H ∧
    (tip prices' k).apex ≤ money * (lighthouse L (target b) s.v).stoneHeight x d := by
  rw [c.charges]
  have p := mul_nonneg (Nat.cast_nonneg D.d) a.threshold.broad.le
  refine ⟨(c.well a k).trans (le_trans ?_ limit),(c.well a k).trans ?_⟩
  · rw [mul_comm _ (_*s.v),mul_comm _ s.v]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (c.j.reach_le ..) s.pos.le) p
  · apply mul_le_mul_of_nonneg_right enough (lighthouse_nonneg ..) |>.trans' _
    apply mul_le_mul_of_nonneg_left _ p
    rcases lt_or_ge 0 (c.j.reach s v.u) with h|h
    · exact le_lighthouse _ _ _ _ _ _
        (Spring.before ((c.j.reach_le ..).trans a.threshold.tiny)) (c.radius a h).crossNear
    exact (mul_nonpos_of_nonpos_of_nonneg h s.pos.le).trans (lighthouse_nonneg ..)

end Receipt

variable [Nonempty J] [Fintype I] [Nonempty I] [HarnessLaw S]

namespace Approved

variable (a : v.Approved s b W g r) {money H : ℝ}
    (enough : D.d*g ≤ money) (limit : (s.v*v.u)*(D.d*g) ≤ H)

include a enough limit

private lemma sweets (x d) :
    let p := v.prices s b W g r x d
    Sweet (s.v*(v.u*D.κ)) p ∧ ∀ k, (tip p k).apex ≤ H ∧
    (tip p k).apex ≤ money * (lighthouse L (target b) s.v).stoneHeight x d := by
  rcases a.receipt x d with z|⟨⟨c⟩⟩
  · have e : v.prices s b W g r x d = 0 := funext fun _ => congrFun z _
    have p := mul_nonneg (Nat.cast_nonneg D.d) a.threshold.broad.le
    rw [e]
    exact ⟨sweet_zero (mul_nonneg s.pos.le (mul_nonneg a.threshold.upos.le a.fit.κ.le)),
      fun _ => ⟨(mul_nonneg (mul_nonneg s.pos.le a.threshold.upos.le) p).trans limit,
        mul_nonneg (p.trans enough) (lighthouse_nonneg ..)⟩⟩
  · exact ⟨c.sweet a,c.paid a enough limit⟩

lemma serves [DeputyLaw S.duo]
    {m : Banquet w h D} {p}
    (ready : m.Ready p v.m v.u) {c : ℚ} (fee : (c:ℝ) = D.friction v.u) :
    ∃ snack : Serving L S.duo F K,
      snack.Prepared s.t s.v (v.u*D.κ) money H (target b) W ∧
      (m.buffet p v.u).Seasoned b snack (fun _ => c) ∧
      snack.price = v.prices s b W g r := by
  choose height cast good weather using a.peddle
  have sweets := a.sweets enough limit
  let snack : Serving L S.duo F K :=
    ⟨fun i => (post b W r).axle (height (channel i)),v.prices s b W g r⟩
  refine ⟨snack,⟨fun _ => rfl,fun _ => post_window (b:=b) (r:=r) a.air.clopen,fun _ => good _,
    fun _ => weather _,fun x d => (sweets x d).1,fun x d k => ((sweets x d).2 k).1,
    fun x d k => ((sweets x d).2 k).2⟩,?_,rfl⟩
  intro _ _ _ _ _ q _ alg
  refine ⟨q.join,q.foot_join,fun _ => q.match_join,fun k => ?_⟩
  let pay (i : Snack K) := height (channel i) q.spin.A ⟨q.spin.x,q.spin.hx⟩
  change q.a.eval (m.ticket k).D = pay (some (k,.apex)) - pay (some (k,.shallow)) ∧
    (0 < q.a.eval (m.ticket k).D →
      pay (some (k,.apex)) - q.a.eval (m.ticket k).fee = c + _)
  unfold pay
  rw [(cast _).normalized,(cast _).normalized,fee]
  exact q.match_prices (m:=m) alg (Disc.wheel_mounted b) a.clearance ready k

end Approved
end Wax
end OAI.NumberTheory.Langlands.LatticeModifications.Link
